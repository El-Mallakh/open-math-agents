-- fac_part_16.lean (t387): gap-table entries 6400..6799 (400 entries).
-- hprime_6400.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_6400 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (3139461761, 1), (4097840740479153626657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP12.primeP3139461761
  · exact FacP24.primeP4097840740479153626657

private theorem hprime_6401 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (34700687411021, 1), (384537166049258669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP17.primeP34700687411021
  · exact FacP21.primeP384537166049258669

private theorem hprime_6402 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (733, 1), (729877, 1), (4015130655162858847633229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP733
  · exact FacP5.primeP729877
  · exact FacP25.primeP4015130655162858847633229

private theorem hprime_6403 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (12930857, 1), (280188911749, 1), (8149743535621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP12930857
  · exact FacP15.primeP280188911749
  · exact FacP16.primeP8149743535621

private theorem hprime_6404 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (197, 1), (42829, 1), (8209181355708411294684953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP2.primeP42829
  · exact FacP26.primeP8209181355708411294684953

private theorem hprime_6405 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (27031, 1), (19556123, 1), (4061592563457940941293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP27031
  · exact FacP8.primeP19556123
  · exact FacP24.primeP4061592563457940941293

private theorem hprime_6406 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (10625743923580453, 1), (11885031159714589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP19.primeP10625743923580453
  · exact FacP19.primeP11885031159714589

private theorem hprime_6407 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (55619, 1), (123457, 1), (312640486349616744269473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP55619
  · exact FacP3.primeP123457
  · exact FacP25.primeP312640486349616744269473

private theorem hprime_6408 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (247781167, 1), (9283202081, 1), (1179823527437, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP10.primeP247781167
  · exact FacP13.primeP9283202081
  · exact FacP15.primeP1179823527437

private theorem hprime_6409 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (521, 1), (5927, 1), (53206771, 1), (13063357140497217577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP521
  · exact FacP0.primeP5927
  · exact FacP9.primeP53206771
  · exact FacP22.primeP13063357140497217577

private theorem hprime_6410 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (28019, 1), (65917541, 1), (851675491, 1), (33277452841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP1.primeP28019
  · exact FacP9.primeP65917541
  · exact FacP11.primeP851675491
  · exact FacP13.primeP33277452841

private theorem hprime_6411 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (1713424877, 1), (25561376816607795801293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1713424877
  · exact FacP24.primeP25561376816607795801293

private theorem hprime_6412 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (22714141, 1), (75163219, 1), (43344853887207949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP8.primeP22714141
  · exact FacP9.primeP75163219
  · exact FacP20.primeP43344853887207949

private theorem hprime_6413 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (43, 1), (53, 1), (1033, 1), (175828153, 1), (8862434845691040067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP1033
  · exact FacP10.primeP175828153
  · exact FacP22.primeP8862434845691040067

private theorem hprime_6414 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (4567079984900897, 1), (20425506754314689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP19.primeP4567079984900897
  · exact FacP20.primeP20425506754314689

private theorem hprime_6415 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6643829, 1), (322921054536356838857416021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP6643829
  · exact FacP27.primeP322921054536356838857416021

private theorem hprime_6416 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (263, 1), (42773, 1), (2095593990544812524058151, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP2.primeP42773
  · exact FacP25.primeP2095593990544812524058151

private theorem hprime_6417 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (209838326657, 1), (41379583160386103491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP14.primeP209838326657
  · exact FacP22.primeP41379583160386103491

private theorem hprime_6418 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (131, 1), (1453, 1), (758729, 1), (3777932029, 1), (95866190633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP1453
  · exact FacP5.primeP758729
  · exact FacP12.primeP3777932029
  · exact FacP14.primeP95866190633

private theorem hprime_6419 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (131, 1), (8713, 1), (60661, 1), (3719563, 1), (287098828688549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP8713
  · exact FacP2.primeP60661
  · exact FacP7.primeP3719563
  · exact FacP18.primeP287098828688549

private theorem hprime_6420 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (145753, 1), (625833465073, 1), (206669690267917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP3.primeP145753
  · exact FacP15.primeP625833465073
  · exact FacP18.primeP206669690267917

private theorem hprime_6421 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12541, 1), (124761297580879377728545391479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP12541
  · exact FacP28.primeP124761297580879377728545391479

private theorem hprime_6422 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (227, 1), (1249, 1), (9319, 1), (6276901, 1), (18456896901738671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP0.primeP1249
  · exact FacP0.primeP9319
  · exact FacP7.primeP6276901
  · exact FacP20.primeP18456896901738671

private theorem hprime_6423 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (668096209998001, 1), (180144137296737893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP668096209998001
  · exact FacP20.primeP180144137296737893

private theorem hprime_6424 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (53347018989613, 1), (40158358090965753043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP53347018989613
  · exact FacP22.primeP40158358090965753043

private theorem hprime_6425 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1033814201630711, 1), (2072140056931930319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP1033814201630711
  · exact FacP21.primeP2072140056931930319

private theorem hprime_6426 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (17, 1), (53, 1), (113, 1), (3361, 1), (40903, 1), (54983, 1), (872912914518899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP3361
  · exact FacP2.primeP40903
  · exact FacP2.primeP54983
  · exact FacP18.primeP872912914518899

private theorem hprime_6427 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (31970845669653436814512684115867, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP29.primeP31970845669653436814512684115867

private theorem hprime_6428 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2141684074827847962426302920197239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2141684074827847962426302920197239

private theorem hprime_6429 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2141321520478965718500818118454109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2141321520478965718500818118454109

private theorem hprime_6430 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (4973, 1), (265987, 1), (39481590947058513924449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP4973
  · exact FacP4.primeP265987
  · exact FacP24.primeP39481590947058513924449

private theorem hprime_6431 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (719, 1), (119923, 1), (4693476709, 1), (10200197194777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP0.primeP719
  · exact FacP3.primeP119923
  · exact FacP12.primeP4693476709
  · exact FacP16.primeP10200197194777

private theorem hprime_6432 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (43, 1), (53, 1), (12301, 1), (311290769301457855686243751, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP1.primeP12301
  · exact FacP27.primeP311290769301457855686243751

private theorem hprime_6433 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (214499, 1), (9978578604701315242089981341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP214499
  · exact FacP27.primeP9978578604701315242089981341

private theorem hprime_6434 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (784939, 1), (7194260342091888376771319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP5.primeP784939
  · exact FacP26.primeP7194260342091888376771319

private theorem hprime_6435 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (28451743, 1), (3958897642807910921346677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP8.primeP28451743
  · exact FacP25.primeP3958897642807910921346677

private theorem hprime_6436 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (479, 1), (863, 1), (6053, 1), (70528819, 1), (1732232099764093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP479
  · exact FacP0.primeP863
  · exact FacP0.primeP6053
  · exact FacP9.primeP70528819
  · exact FacP19.primeP1732232099764093

private theorem hprime_6437 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (9323, 1), (475151, 1), (1743830505255716635129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP9323
  · exact FacP5.primeP475151
  · exact FacP23.primeP1743830505255716635129

private theorem hprime_6438 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (6154333, 1), (272149071001, 1), (29696873208161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP7.primeP6154333
  · exact FacP15.primeP272149071001
  · exact FacP17.primeP29696873208161

private theorem hprime_6439 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (125803748608158365543006192498617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP125803748608158365543006192498617

private theorem hprime_6440 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (61, 1), (191, 1), (19073, 1), (16548296747, 1), (18756654102149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP191
  · exact FacP1.primeP19073
  · exact FacP13.primeP16548296747
  · exact FacP17.primeP18756654102149

private theorem hprime_6441 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (149, 1), (844050300160315036132119095923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP28.primeP844050300160315036132119095923

private theorem hprime_6442 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (5981, 1), (3751689386213, 1), (3285339947366597, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP5981
  · exact FacP16.primeP3751689386213
  · exact FacP19.primeP3285339947366597

private theorem hprime_6443 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (44279, 1), (9541157, 1), (5059964110075194200003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP44279
  · exact FacP8.primeP9541157
  · exact FacP24.primeP5059964110075194200003

private theorem hprime_6444 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2554330741, 1), (836844222364329744653999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP2554330741
  · exact FacP25.primeP836844222364329744653999

private theorem hprime_6445 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (3185920814590772683096275869029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP29.primeP3185920814590772683096275869029

private theorem hprime_6446 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (282729241, 1), (762570096683, 1), (762582817631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP282729241
  · exact FacP15.primeP762570096683
  · exact FacP15.primeP762582817631

private theorem hprime_6447 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (2741, 1), (4135357, 1), (5993271041, 1), (130533089747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP0.primeP2741
  · exact FacP7.primeP4135357
  · exact FacP12.primeP5993271041
  · exact FacP14.primeP130533089747

private theorem hprime_6448 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 2), (574311610722171777887707346359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP28.primeP574311610722171777887707346359

private theorem hprime_6449 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 2), (44431627, 1), (190094063, 1), (367193142320651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP44431627
  · exact FacP10.primeP190094063
  · exact FacP18.primeP367193142320651

private theorem hprime_6450 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 2), (23, 1), (53, 1), (200457463, 1), (1283520415147644390131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP10.primeP200457463
  · exact FacP23.primeP1283520415147644390131

private theorem hprime_6451 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9415339, 1), (1630134853, 1), (139169252858885267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP9415339
  · exact FacP11.primeP1630134853
  · exact FacP20.primeP139169252858885267

private theorem hprime_6452 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (631, 1), (8545200417829, 1), (396082573553933191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP631
  · exact FacP16.primeP8545200417829
  · exact FacP21.primeP396082573553933191

private theorem hprime_6453 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (61981, 1), (111169138138862396328712547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP2.primeP61981
  · exact FacP26.primeP111169138138862396328712547

private theorem hprime_6454 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (569, 1), (79181318393, 1), (45687196377667921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP569
  · exact FacP14.primeP79181318393
  · exact FacP20.primeP45687196377667921

private theorem hprime_6455 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (158892607, 1), (433337735259094413620377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP10.primeP158892607
  · exact FacP25.primeP433337735259094413620377

private theorem hprime_6456 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 2), (53, 1), (397, 1), (5685403, 1), (1484402240894964913567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP397
  · exact FacP7.primeP5685403
  · exact FacP23.primeP1484402240894964913567

private theorem hprime_6457 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (18097, 1), (40387, 1), (9753169, 1), (299290798996243349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP18097
  · exact FacP2.primeP40387
  · exact FacP8.primeP9753169
  · exact FacP21.primeP299290798996243349

private theorem hprime_6458 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (6563, 1), (46437676512637593051879360479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6563
  · exact FacP28.primeP46437676512637593051879360479

private theorem hprime_6459 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (39625627, 1), (32719398311, 1), (1645282046921147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP39625627
  · exact FacP13.primeP32719398311
  · exact FacP19.primeP1645282046921147

private theorem hprime_6460 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (196831, 1), (1834191119549, 1), (39123086463281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP4.primeP196831
  · exact FacP16.primeP1834191119549
  · exact FacP17.primeP39123086463281

private theorem hprime_6461 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (942521, 1), (1003273, 1), (2255432300625506136523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP942521
  · exact FacP5.primeP1003273
  · exact FacP23.primeP2255432300625506136523

private theorem hprime_6462 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (114883, 1), (11960651, 1), (1333848311, 1), (89508277861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP114883
  · exact FacP8.primeP11960651
  · exact FacP11.primeP1333848311
  · exact FacP14.primeP89508277861

private theorem hprime_6463 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (557, 1), (96822712230617051254882898213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP28.primeP96822712230617051254882898213

private theorem hprime_6464 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (151, 1), (1702717, 1), (169249040689959577795673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP6.primeP1702717
  · exact FacP25.primeP169249040689959577795673

private theorem hprime_6465 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (117691739549, 1), (18114661924669911986591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP117691739549
  · exact FacP24.primeP18114661924669911986591

private theorem hprime_6466 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (3313, 1), (31414372793, 1), (1204905261899179213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP3313
  · exact FacP13.primeP31414372793
  · exact FacP21.primeP1204905261899179213

private theorem hprime_6467 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (157, 1), (4583429, 1), (5098042763841140389373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP157
  · exact FacP7.primeP4583429
  · exact FacP24.primeP5098042763841140389373

private theorem hprime_6468 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (14957, 1), (39311243586361, 1), (139989815267543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP1.primeP14957
  · exact FacP17.primeP39311243586361
  · exact FacP18.primeP139989815267543

private theorem hprime_6469 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (120713, 1), (15499261629001, 1), (6315465595546927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP120713
  · exact FacP17.primeP15499261629001
  · exact FacP19.primeP6315465595546927

private theorem hprime_6470 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (4241, 1), (15761889757, 1), (80308544957003351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP397
  · exact FacP0.primeP4241
  · exact FacP13.primeP15761889757
  · exact FacP20.primeP80308544957003351

private theorem hprime_6471 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (821573, 1), (3783821, 1), (685518727000781706023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP821573
  · exact FacP7.primeP3783821
  · exact FacP23.primeP685518727000781706023

private theorem hprime_6472 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (680597, 1), (5315769863671782377118073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP5.primeP680597
  · exact FacP26.primeP5315769863671782377118073

private theorem hprime_6473 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (51691, 1), (3935563, 1), (107969831, 1), (1065938548723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP51691
  · exact FacP7.primeP3935563
  · exact FacP10.primeP107969831
  · exact FacP15.primeP1065938548723

private theorem hprime_6474 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (14256883, 1), (5152304060208117671905027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP8.primeP14256883
  · exact FacP26.primeP5152304060208117671905027

private theorem hprime_6475 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3665930869, 1), (426577914669528402710431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP3665930869
  · exact FacP25.primeP426577914669528402710431

private theorem hprime_6476 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (10729, 1), (28357535460116982135761561603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10729
  · exact FacP28.primeP28357535460116982135761561603

private theorem hprime_6477 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2129374444083935452695165515476739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2129374444083935452695165515476739

private theorem hprime_6478 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2268779, 1), (6050356303, 1), (22158476042906171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2268779
  · exact FacP12.primeP6050356303
  · exact FacP20.primeP22158476042906171

private theorem hprime_6479 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (64627, 1), (20910862805669, 1), (54312028790267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP2.primeP64627
  · exact FacP17.primeP20910862805669
  · exact FacP17.primeP54312028790267

private theorem hprime_6480 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (8649691, 1), (526852137858815689187287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP8.primeP8649691
  · exact FacP25.primeP526852137858815689187287

private theorem hprime_6481 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (8219, 1), (1729457, 1), (500685837181390511117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP8219
  · exact FacP6.primeP1729457
  · exact FacP23.primeP500685837181390511117

private theorem hprime_6482 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (719, 1), (2959064251110619016368458963631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP719
  · exact FacP29.primeP2959064251110619016368458963631

private theorem hprime_6483 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (6343842059, 1), (25796630458246417637677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP6343842059
  · exact FacP24.primeP25796630458246417637677

private theorem hprime_6484 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (11166427, 1), (2843339245911611219052001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP8.primeP11166427
  · exact FacP25.primeP2843339245911611219052001

private theorem hprime_6485 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (61, 1), (83, 1), (109, 1), (1857355957, 1), (9563573814977593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP83
  · exact FacP0.primeP109
  · exact FacP12.primeP1857355957
  · exact FacP19.primeP9563573814977593

private theorem hprime_6486 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (4393680839, 1), (8999768989, 1), (2831259349091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP12.primeP4393680839
  · exact FacP13.primeP8999768989
  · exact FacP16.primeP2831259349091

private theorem hprime_6487 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (53611, 1), (642447822838103933539189681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP53611
  · exact FacP27.primeP642447822838103933539189681

private theorem hprime_6488 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (7235185245161, 1), (22607500817302409123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP7235185245161
  · exact FacP22.primeP22607500817302409123

private theorem hprime_6489 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (17, 1), (19, 1), (41, 1), (53, 1), (6223766417261, 1), (526503933395707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP16.primeP6223766417261
  · exact FacP18.primeP526503933395707

private theorem hprime_6490 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1861, 1), (149861, 1), (5367737, 1), (1420267476880711507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1861
  · exact FacP3.primeP149861
  · exact FacP7.primeP5367737
  · exact FacP21.primeP1420267476880711507

private theorem hprime_6491 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (109, 1), (337, 1), (907, 1), (2774576154122424675042193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP337
  · exact FacP0.primeP907
  · exact FacP25.primeP2774576154122424675042193

private theorem hprime_6492 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (844643161, 1), (10379988433, 1), (242494355264893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP844643161
  · exact FacP13.primeP10379988433
  · exact FacP18.primeP242494355264893

private theorem hprime_6493 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10007, 1), (101141, 1), (2100467819490203674194157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10007
  · exact FacP3.primeP101141
  · exact FacP25.primeP2100467819490203674194157

private theorem hprime_6494 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (943799, 1), (3888611, 1), (18684379084954117421, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP5.primeP943799
  · exact FacP7.primeP3888611
  · exact FacP22.primeP18684379084954117421

private theorem hprime_6495 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (17957, 1), (118333683505162982864390016937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP17957
  · exact FacP28.primeP118333683505162982864390016937

private theorem hprime_6496 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11556533, 1), (5944785047, 1), (22757936041388059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP11556533
  · exact FacP12.primeP5944785047
  · exact FacP20.primeP22757936041388059

private theorem hprime_6497 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (133166519183, 1), (15955944383538433084033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP133166519183
  · exact FacP24.primeP15955944383538433084033

private theorem hprime_6498 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (70573, 1), (51678383, 1), (582544434421993008671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP70573
  · exact FacP9.primeP51678383
  · exact FacP23.primeP582544434421993008671

private theorem hprime_6499 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (448424531, 1), (473029873, 1), (10014964378418603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP448424531
  · exact FacP11.primeP473029873
  · exact FacP19.primeP10014964378418603

private theorem hprime_6500 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (53995154599783, 1), (39340487797171212383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP53995154599783
  · exact FacP22.primeP39340487797171212383

private theorem hprime_6501 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (9781, 1), (86323, 1), (352637, 1), (1019160121317441377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP9781
  · exact FacP3.primeP86323
  · exact FacP4.primeP352637
  · exact FacP21.primeP1019160121317441377

private theorem hprime_6502 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (1847, 1), (18847699179087969587411485277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP1847
  · exact FacP27.primeP18847699179087969587411485277

private theorem hprime_6503 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (1179223, 1), (9140465044174005600907019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP6.primeP1179223
  · exact FacP26.primeP9140465044174005600907019

private theorem hprime_6504 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4831, 1), (67871867813, 1), (6475095664769860753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4831
  · exact FacP14.primeP67871867813
  · exact FacP22.primeP6475095664769860753

private theorem hprime_6505 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (4129, 1), (15403481, 1), (145766382320235452579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP0.primeP4129
  · exact FacP8.primeP15403481
  · exact FacP23.primeP145766382320235452579

private theorem hprime_6506 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2895048326928143, 1), (733249151077230773, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP2895048326928143
  · exact FacP21.primeP733249151077230773

private theorem hprime_6507 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (23, 1), (53, 1), (227, 1), (23497, 1), (10960583, 1), (4601926195028453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP1.primeP23497
  · exact FacP8.primeP10960583
  · exact FacP19.primeP4601926195028453

private theorem hprime_6508 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61238173, 1), (34657968528181326354259043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP61238173
  · exact FacP26.primeP34657968528181326354259043

private theorem hprime_6509 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (22340041, 1), (214029294599, 1), (443840685693371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP22340041
  · exact FacP14.primeP214029294599
  · exact FacP18.primeP443840685693371

private theorem hprime_6510 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2121829258524348056618068313318059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2121829258524348056618068313318059

private theorem hprime_6511 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (23525141, 1), (41792625871, 1), (5978099376859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP8.primeP23525141
  · exact FacP13.primeP41792625871
  · exact FacP16.primeP5978099376859

private theorem hprime_6512 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (53, 1), (336866711, 1), (6451158689, 1), (5777012210659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP336866711
  · exact FacP12.primeP6451158689
  · exact FacP16.primeP5777012210659

private theorem hprime_6513 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (83, 1), (113, 1), (5516809202623232083780342981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP113
  · exact FacP27.primeP5516809202623232083780342981

private theorem hprime_6514 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1258217, 1), (1685995424956781320225204667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1258217
  · exact FacP27.primeP1685995424956781320225204667

private theorem hprime_6515 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (641, 1), (2203, 1), (444979, 1), (3375342221603493038767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP641
  · exact FacP0.primeP2203
  · exact FacP5.primeP444979
  · exact FacP24.primeP3375342221603493038767

private theorem hprime_6516 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (14931685189, 1), (2119609820039968030543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP13.primeP14931685189
  · exact FacP23.primeP2119609820039968030543

private theorem hprime_6517 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (479, 1), (39023, 1), (41593, 1), (160419347239917850867, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP479
  · exact FacP2.primeP39023
  · exact FacP2.primeP41593
  · exact FacP23.primeP160419347239917850867

private theorem hprime_6518 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (281, 1), (367, 1), (3907, 1), (35313353576007137991169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP281
  · exact FacP0.primeP367
  · exact FacP0.primeP3907
  · exact FacP24.primeP35313353576007137991169

private theorem hprime_6519 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (1613, 1), (2029, 1), (91257203, 1), (20338729518294881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP0.primeP1613
  · exact FacP0.primeP2029
  · exact FacP9.primeP91257203
  · exact FacP20.primeP20338729518294881

private theorem hprime_6520 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (15731, 1), (149888228359897405736295131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP15731
  · exact FacP26.primeP149888228359897405736295131

private theorem hprime_6521 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (539653612621, 1), (3927378581279334133279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP539653612621
  · exact FacP24.primeP3927378581279334133279

private theorem hprime_6522 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (17977, 1), (823219, 1), (143165186821528226695693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP17977
  · exact FacP5.primeP823219
  · exact FacP25.primeP143165186821528226695693

private theorem hprime_6523 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (60083, 1), (18946427, 1), (4936567815261911177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP2.primeP60083
  · exact FacP8.primeP18946427
  · exact FacP22.primeP4936567815261911177

private theorem hprime_6524 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (379295149, 1), (5585472087438444291436211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP379295149
  · exact FacP26.primeP5585472087438444291436211

private theorem hprime_6525 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (13886597, 1), (152551576711107892763931397, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP13886597
  · exact FacP26.primeP152551576711107892763931397

private theorem hprime_6526 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (1211606704378351, 1), (3696534440221411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP19.primeP1211606704378351
  · exact FacP19.primeP3696534440221411

private theorem hprime_6527 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (41539, 1), (3451031, 1), (77571779, 1), (27208667360057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP41539
  · exact FacP7.primeP3451031
  · exact FacP9.primeP77571779
  · exact FacP17.primeP27208667360057

private theorem hprime_6528 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (39797575337929, 1), (5455884888258912253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP39797575337929
  · exact FacP22.primeP5455884888258912253

private theorem hprime_6529 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1563047906892721114803052147194959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1563047906892721114803052147194959

private theorem hprime_6530 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (193, 1), (11532896597, 1), (17951183784123155693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP13.primeP11532896597
  · exact FacP22.primeP17951183784123155693

private theorem hprime_6531 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (1002191, 1), (86963593, 1), (31840980596213081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP5.primeP1002191
  · exact FacP9.primeP86963593
  · exact FacP20.primeP31840980596213081

private theorem hprime_6532 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (83, 1), (107, 1), (12547309475974116231199526831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP107
  · exact FacP27.primeP12547309475974116231199526831

private theorem hprime_6533 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (14067281, 1), (21499741045885053184598377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP14067281
  · exact FacP26.primeP21499741045885053184598377

private theorem hprime_6534 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (499, 1), (1019, 1), (6101, 1), (2654813092556989448827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP0.primeP499
  · exact FacP0.primeP1019
  · exact FacP0.primeP6101
  · exact FacP23.primeP2654813092556989448827

private theorem hprime_6535 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (181439, 1), (2450156759, 1), (153544176858711239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP4.primeP181439
  · exact FacP12.primeP2450156759
  · exact FacP20.primeP153544176858711239

private theorem hprime_6536 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (46091, 1), (45907853914366940169243357479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP46091
  · exact FacP28.primeP45907853914366940169243357479

private theorem hprime_6537 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (719, 1), (1416137, 1), (632655914983, 1), (3284121360761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP719
  · exact FacP6.primeP1416137
  · exact FacP15.primeP632655914983
  · exact FacP16.primeP3284121360761

private theorem hprime_6538 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (9318670914500380518152924024957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP29.primeP9318670914500380518152924024957

private theorem hprime_6539 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (7767899, 1), (1425667452279269584580101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP7.primeP7767899
  · exact FacP25.primeP1425667452279269584580101

private theorem hprime_6540 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (19, 1), (53, 1), (4423, 1), (8670583, 1), (47636621, 1), (360538075741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP4423
  · exact FacP8.primeP8670583
  · exact FacP9.primeP47636621
  · exact FacP15.primeP360538075741

private theorem hprime_6541 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (433051, 1), (115439399, 1), (111619649472081979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP5.primeP433051
  · exact FacP10.primeP115439399
  · exact FacP20.primeP111619649472081979

private theorem hprime_6542 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (941, 1), (4080163, 1), (32917888859, 1), (187982785073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP941
  · exact FacP7.primeP4080163
  · exact FacP13.primeP32917888859
  · exact FacP14.primeP187982785073

private theorem hprime_6543 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131771, 1), (259165019, 1), (61913635910177263711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP131771
  · exact FacP10.primeP259165019
  · exact FacP22.primeP61913635910177263711

private theorem hprime_6544 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4192283, 1), (2372215277, 1), (1187209986954891049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP4192283
  · exact FacP12.primeP2372215277
  · exact FacP21.primeP1187209986954891049

private theorem hprime_6545 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1949, 1), (62483, 1), (17361047795193984319950377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1949
  · exact FacP2.primeP62483
  · exact FacP26.primeP17361047795193984319950377

private theorem hprime_6546 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2113977259608745045669577157902339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2113977259608745045669577157902339

private theorem hprime_6547 : ∀ q e, (q, e) ∈ [(5, 2), (13, 2), (23, 1), (58883480693, 1), (11610513551250295559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP14.primeP58883480693
  · exact FacP22.primeP11610513551250295559

private theorem hprime_6548 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12647, 1), (69149, 1), (7358006401, 1), (328449081317153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP12647
  · exact FacP3.primeP69149
  · exact FacP12.primeP7358006401
  · exact FacP18.primeP328449081317153

private theorem hprime_6549 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (1933, 1), (18440816599, 1), (4560596079205492259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1933
  · exact FacP13.primeP18440816599
  · exact FacP22.primeP4560596079205492259

private theorem hprime_6550 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (151391, 1), (1994057821545286066733602547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP151391
  · exact FacP27.primeP1994057821545286066733602547

private theorem hprime_6551 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2113136837310386231864876270290289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2113136837310386231864876270290289

private theorem hprime_6552 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (131, 1), (6607, 1), (12781, 1), (237911, 1), (7503221403297491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP131
  · exact FacP0.primeP6607
  · exact FacP1.primeP12781
  · exact FacP4.primeP237911
  · exact FacP19.primeP7503221403297491

private theorem hprime_6553 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (2053, 1), (624251, 1), (19441957, 1), (281723843397379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP2053
  · exact FacP5.primeP624251
  · exact FacP8.primeP19441957
  · exact FacP18.primeP281723843397379

private theorem hprime_6554 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (367, 1), (54713, 1), (263293, 1), (399637210997477198003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP2.primeP54713
  · exact FacP4.primeP263293
  · exact FacP23.primeP399637210997477198003

private theorem hprime_6555 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (157, 1), (491, 1), (9916605542087, 1), (45303341051471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP157
  · exact FacP0.primeP491
  · exact FacP16.primeP9916605542087
  · exact FacP17.primeP45303341051471

private theorem hprime_6556 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (322057, 1), (6559138936059707812850777237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP322057
  · exact FacP27.primeP6559138936059707812850777237

private theorem hprime_6557 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (881017, 1), (3362645443827977147667679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP5.primeP881017
  · exact FacP25.primeP3362645443827977147667679

private theorem hprime_6558 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (15607983741631, 1), (4365211277248174669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP17.primeP15607983741631
  · exact FacP22.primeP4365211277248174669

private theorem hprime_6559 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (971, 1), (1187, 1), (1681619, 1), (37568122732203297667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP971
  · exact FacP0.primeP1187
  · exact FacP6.primeP1681619
  · exact FacP22.primeP37568122732203297667

private theorem hprime_6560 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (3771230623, 1), (13656514520845519985773, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP12.primeP3771230623
  · exact FacP24.primeP13656514520845519985773

private theorem hprime_6561 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (67, 2), (219491, 1), (112770730018887474671069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP4.primeP219491
  · exact FacP25.primeP112770730018887474671069

private theorem hprime_6562 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5689, 1), (19081, 1), (1327111, 1), (14650091669249687291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5689
  · exact FacP1.primeP19081
  · exact FacP6.primeP1327111
  · exact FacP22.primeP14650091669249687291

private theorem hprime_6563 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2549, 1), (846730403, 1), (977807149018522920247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2549
  · exact FacP11.primeP846730403
  · exact FacP23.primeP977807149018522920247

private theorem hprime_6564 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (35053, 1), (44577243696962751216387866863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP35053
  · exact FacP28.primeP44577243696962751216387866863

private theorem hprime_6565 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2591, 1), (47903755798715261590896313547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP2591
  · exact FacP28.primeP47903755798715261590896313547

private theorem hprime_6566 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (257, 1), (311, 1), (115274225593181344641582173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP0.primeP257
  · exact FacP0.primeP311
  · exact FacP26.primeP115274225593181344641582173

private theorem hprime_6567 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (379, 1), (25653451400283409958428839313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP28.primeP25653451400283409958428839313

private theorem hprime_6568 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (797, 1), (587124409, 1), (67293521561915524279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP797
  · exact FacP11.primeP587124409
  · exact FacP22.primeP67293521561915524279

private theorem hprime_6569 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (806521, 1), (2615650308217466182466784559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP806521
  · exact FacP27.primeP2615650308217466182466784559

private theorem hprime_6570 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (821, 1), (5009, 1), (8269, 1), (400370941, 1), (962390938129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP821
  · exact FacP0.primeP5009
  · exact FacP0.primeP8269
  · exact FacP10.primeP400370941
  · exact FacP15.primeP962390938129

private theorem hprime_6571 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (219071, 1), (487247, 1), (1162419770385382228091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP4.primeP219071
  · exact FacP5.primeP487247
  · exact FacP23.primeP1162419770385382228091

private theorem hprime_6572 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 2), (53, 1), (472908136556727043031517259601, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP28.primeP472908136556727043031517259601

private theorem hprime_6573 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3181657, 1), (4719972603127, 1), (140364327855181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3181657
  · exact FacP16.primeP4719972603127
  · exact FacP18.primeP140364327855181

private theorem hprime_6574 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2221, 1), (47849138563, 1), (19833629726464438243, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2221
  · exact FacP14.primeP47849138563
  · exact FacP22.primeP19833629726464438243

private theorem hprime_6575 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (16087163393267292114539011335689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP29.primeP16087163393267292114539011335689

private theorem hprime_6576 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (1013, 1), (31467983, 1), (35734093, 1), (4590150842729, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1013
  · exact FacP9.primeP31467983
  · exact FacP9.primeP35734093
  · exact FacP16.primeP4590150842729

private theorem hprime_6577 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (9173, 1), (48989, 1), (471259, 1), (3059527, 1), (464564966597, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP9173
  · exact FacP2.primeP48989
  · exact FacP5.primeP471259
  · exact FacP7.primeP3059527
  · exact FacP15.primeP464564966597

private theorem hprime_6578 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10663, 1), (189052010699, 1), (1045120869537123257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10663
  · exact FacP14.primeP189052010699
  · exact FacP21.primeP1045120869537123257

private theorem hprime_6579 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (12583, 1), (429589, 1), (93105091, 1), (182003768157829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP1.primeP12583
  · exact FacP5.primeP429589
  · exact FacP9.primeP93105091
  · exact FacP18.primeP182003768157829

private theorem hprime_6580 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (32229499, 1), (65365556901762610606747141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP32229499
  · exact FacP26.primeP65365556901762610606747141

private theorem hprime_6581 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (9907, 1), (1071491411, 1), (10444637019345541403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP1.primeP9907
  · exact FacP11.primeP1071491411
  · exact FacP22.primeP10444637019345541403

private theorem hprime_6582 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (22123, 1), (54670849493041, 1), (102422941804219, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP1.primeP22123
  · exact FacP17.primeP54670849493041
  · exact FacP17.primeP102422941804219

private theorem hprime_6583 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1297, 1), (2292887, 1), (708066340441547985199531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1297
  · exact FacP6.primeP2292887
  · exact FacP25.primeP708066340441547985199531

private theorem hprime_6584 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2207184163, 1), (6167137727, 1), (22098349682987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP2207184163
  · exact FacP12.primeP6167137727
  · exact FacP17.primeP22098349682987

private theorem hprime_6585 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (367, 1), (14918061975283, 1), (54934593501893657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP17.primeP14918061975283
  · exact FacP20.primeP54934593501893657

private theorem hprime_6586 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (983, 1), (2141506865427871641568036476673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP983
  · exact FacP28.primeP2141506865427871641568036476673

private theorem hprime_6587 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (161432359807, 1), (318040228637780973557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP14.primeP161432359807
  · exact FacP23.primeP318040228637780973557

private theorem hprime_6588 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (18598335157687, 1), (83997950590749964697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP18598335157687
  · exact FacP22.primeP83997950590749964697

private theorem hprime_6589 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (557, 1), (14753, 1), (5227276223171808256486291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP1.primeP14753
  · exact FacP26.primeP5227276223171808256486291

private theorem hprime_6590 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (91688929, 1), (73811076304537094981131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP9.primeP91688929
  · exact FacP24.primeP73811076304537094981131

private theorem hprime_6591 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1493, 1), (5113, 1), (715973, 1), (4200379847, 1), (91675501321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1493
  · exact FacP0.primeP5113
  · exact FacP5.primeP715973
  · exact FacP12.primeP4200379847
  · exact FacP14.primeP91675501321

private theorem hprime_6592 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (13127, 1), (283901357, 1), (1888192823083510369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP1.primeP13127
  · exact FacP10.primeP283901357
  · exact FacP21.primeP1888192823083510369

private theorem hprime_6593 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (23, 1), (18443, 1), (262331, 1), (317722081472990964733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP1.primeP18443
  · exact FacP4.primeP262331
  · exact FacP23.primeP317722081472990964733

private theorem hprime_6594 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1687783, 1), (1246477441631146394127408683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1687783
  · exact FacP27.primeP1246477441631146394127408683

private theorem hprime_6595 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (467, 1), (1195788037, 1), (33331958435642176657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP467
  · exact FacP11.primeP1195788037
  · exact FacP22.primeP33331958435642176657

private theorem hprime_6596 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2103184566429192431142414410747639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2103184566429192431142414410747639

private theorem hprime_6597 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (93871, 1), (22402499627398151479356435509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP93871
  · exact FacP27.primeP22402499627398151479356435509

private theorem hprime_6598 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (2062199, 1), (107039174681, 1), (194416798311539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2062199
  · exact FacP14.primeP107039174681
  · exact FacP18.primeP194416798311539

private theorem hprime_6599 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (72275747, 1), (29093375537000023761274787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP72275747
  · exact FacP26.primeP29093375537000023761274787

private theorem hprime_6600 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (2466449, 1), (27535626231705012548355307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP6.primeP2466449
  · exact FacP26.primeP27535626231705012548355307

private theorem hprime_6601 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (78627827, 1), (3819053387333055133435951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP78627827
  · exact FacP25.primeP3819053387333055133435951

private theorem hprime_6602 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (67, 1), (268880069819, 1), (2845530822571390823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP15.primeP268880069819
  · exact FacP21.primeP2845530822571390823

private theorem hprime_6603 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (2789, 1), (6397, 1), (165463, 1), (10798502393800791829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2789
  · exact FacP0.primeP6397
  · exact FacP4.primeP165463
  · exact FacP22.primeP10798502393800791829

private theorem hprime_6604 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 3), (53, 1), (1776355346186826841305533131873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP28.primeP1776355346186826841305533131873

private theorem hprime_6605 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (29, 1), (53, 1), (1543, 1), (153203419, 1), (1060559123112796907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP1543
  · exact FacP10.primeP153203419
  · exact FacP21.primeP1060559123112796907

private theorem hprime_6606 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (3253, 1), (55065028937, 1), (378350221851138029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP3253
  · exact FacP14.primeP55065028937
  · exact FacP21.primeP378350221851138029

private theorem hprime_6607 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (197, 1), (751, 1), (307073267, 1), (6605339953288048123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP751
  · exact FacP10.primeP307073267
  · exact FacP22.primeP6605339953288048123

private theorem hprime_6608 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1877, 1), (42083, 1), (45689977309, 1), (582024452546081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1877
  · exact FacP2.primeP42083
  · exact FacP14.primeP45689977309
  · exact FacP18.primeP582024452546081

private theorem hprime_6609 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (353, 1), (628699, 1), (1431161, 1), (2441599, 1), (3419563207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP5.primeP628699
  · exact FacP6.primeP1431161
  · exact FacP6.primeP2441599
  · exact FacP12.primeP3419563207

private theorem hprime_6610 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (67732671123022968490082025559439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP67732671123022968490082025559439

private theorem hprime_6611 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (22458795749623, 1), (93470468746669854383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP22458795749623
  · exact FacP23.primeP93470468746669854383

private theorem hprime_6612 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (331, 1), (38069, 1), (521645653519, 1), (5235175448959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP331
  · exact FacP2.primeP38069
  · exact FacP15.primeP521645653519
  · exact FacP16.primeP5235175448959

private theorem hprime_6613 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (295513, 1), (993557, 1), (17062247096192985121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP419
  · exact FacP4.primeP295513
  · exact FacP5.primeP993557
  · exact FacP22.primeP17062247096192985121

private theorem hprime_6614 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (14639, 1), (1080653479, 1), (132654728495408920919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP14639
  · exact FacP11.primeP1080653479
  · exact FacP23.primeP132654728495408920919

private theorem hprime_6615 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151051, 1), (537169, 1), (25861460290815254575781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP151051
  · exact FacP5.primeP537169
  · exact FacP24.primeP25861460290815254575781

private theorem hprime_6616 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (907, 1), (4703, 1), (34757, 1), (3625813, 1), (300260207591563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP907
  · exact FacP0.primeP4703
  · exact FacP2.primeP34757
  · exact FacP7.primeP3625813
  · exact FacP18.primeP300260207591563

private theorem hprime_6617 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (157, 1), (3571, 1), (680879, 1), (5001265933, 1), (13241245627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP157
  · exact FacP0.primeP3571
  · exact FacP5.primeP680879
  · exact FacP12.primeP5001265933
  · exact FacP13.primeP13241245627

private theorem hprime_6618 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (10987, 1), (26171, 1), (119607736531654690754947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP1.primeP10987
  · exact FacP1.primeP26171
  · exact FacP25.primeP119607736531654690754947

private theorem hprime_6619 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (17, 1), (53, 1), (85223, 1), (15911702670309937683611669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP3.primeP85223
  · exact FacP26.primeP15911702670309937683611669

private theorem hprime_6620 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (14639, 1), (1726136864441933697878510957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP1.primeP14639
  · exact FacP27.primeP1726136864441933697878510957

private theorem hprime_6621 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1075013, 1), (10958369, 1), (178007807462181310837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1075013
  · exact FacP8.primeP10958369
  · exact FacP23.primeP178007807462181310837

private theorem hprime_6622 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (89, 1), (409589, 1), (1644979291, 1), (1840299754454351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP5.primeP409589
  · exact FacP11.primeP1644979291
  · exact FacP19.primeP1840299754454351

private theorem hprime_6623 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11967617, 1), (5008703568433, 1), (34977709869119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP11967617
  · exact FacP16.primeP5008703568433
  · exact FacP17.primeP34977709869119

private theorem hprime_6624 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (47362433, 1), (44267207073283886853892933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP47362433
  · exact FacP26.primeP44267207073283886853892933

private theorem hprime_6625 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (89, 1), (50224080340370454910121328479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP89
  · exact FacP28.primeP50224080340370454910121328479

private theorem hprime_6626 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (47797966738909, 1), (43847168874662332321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP47797966738909
  · exact FacP22.primeP43847168874662332321

private theorem hprime_6627 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23, 2), (53, 1), (281, 1), (37871, 1), (28786687, 1), (760734915588379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP2.primeP37871
  · exact FacP8.primeP28786687
  · exact FacP18.primeP760734915588379

private theorem hprime_6628 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (471955316039, 1), (4440095271063005670481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP471955316039
  · exact FacP24.primeP4440095271063005670481

private theorem hprime_6629 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (641, 1), (146749, 1), (715973, 1), (31107437463976799087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP641
  · exact FacP3.primeP146749
  · exact FacP5.primeP715973
  · exact FacP22.primeP31107437463976799087

private theorem hprime_6630 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1504256249, 1), (44925614297388363581981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP11.primeP1504256249
  · exact FacP24.primeP44925614297388363581981

private theorem hprime_6631 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (78719099363, 1), (26612713952048222755243, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP78719099363
  · exact FacP24.primeP26612713952048222755243

private theorem hprime_6632 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (677, 1), (32251, 1), (2210617, 1), (224849679317673097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP0.primeP677
  · exact FacP2.primeP32251
  · exact FacP6.primeP2210617
  · exact FacP20.primeP224849679317673097

private theorem hprime_6633 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (61, 1), (1183861838090770283200879790111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP28.primeP1183861838090770283200879790111

private theorem hprime_6634 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2399, 1), (838837, 1), (159904207, 1), (6507832313766149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2399
  · exact FacP5.primeP838837
  · exact FacP10.primeP159904207
  · exact FacP19.primeP6507832313766149

private theorem hprime_6635 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4831, 1), (80231, 1), (61585848421, 1), (87717463959439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4831
  · exact FacP3.primeP80231
  · exact FacP14.primeP61585848421
  · exact FacP17.primeP87717463959439

private theorem hprime_6636 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (31, 1), (53, 1), (67, 1), (157, 1), (13023819967503478056747617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP157
  · exact FacP26.primeP13023819967503478056747617

private theorem hprime_6637 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1613, 1), (450803, 1), (92874669597540116812651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1613
  · exact FacP5.primeP450803
  · exact FacP24.primeP92874669597540116812651

private theorem hprime_6638 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5059, 1), (7054771, 1), (58655366400671727072301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5059
  · exact FacP7.primeP7054771
  · exact FacP24.primeP58655366400671727072301

private theorem hprime_6639 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (219894119521, 1), (909167026255702851271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP14.primeP219894119521
  · exact FacP23.primeP909167026255702851271

private theorem hprime_6640 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2757119, 1), (759218512902894995876814211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2757119
  · exact FacP27.primeP759218512902894995876814211

private theorem hprime_6641 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (558757, 1), (193584187, 1), (217431725146880039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP5.primeP558757
  · exact FacP10.primeP193584187
  · exact FacP20.primeP217431725146880039

private theorem hprime_6642 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1357351, 1), (7065293, 1), (2867163389, 1), (10873023101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1357351
  · exact FacP7.primeP7065293
  · exact FacP12.primeP2867163389
  · exact FacP13.primeP10873023101

private theorem hprime_6643 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5478397, 1), (381947367810618783961251097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP5478397
  · exact FacP27.primeP381947367810618783961251097

private theorem hprime_6644 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (476589517, 1), (65528385732183352764701, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP11.primeP476589517
  · exact FacP24.primeP65528385732183352764701

private theorem hprime_6645 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (191, 1), (311, 1), (323155813809944128410781051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP191
  · exact FacP0.primeP311
  · exact FacP27.primeP323155813809944128410781051

private theorem hprime_6646 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (161641, 1), (12942639146334490226319383849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP161641
  · exact FacP27.primeP12942639146334490226319383849

private theorem hprime_6647 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (27260771, 1), (548854593697, 1), (139817780005247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP27260771
  · exact FacP15.primeP548854593697
  · exact FacP18.primeP139817780005247

private theorem hprime_6648 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (13176593, 1), (1211808006736838637443323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP8.primeP13176593
  · exact FacP25.primeP1211808006736838637443323

private theorem hprime_6649 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3323, 1), (629390290615717758709791263233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3323
  · exact FacP28.primeP629390290615717758709791263233

private theorem hprime_6650 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (298769187955085995253211051190177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP298769187955085995253211051190177

private theorem hprime_6651 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (483853, 1), (4322025656906993981493962363, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP483853
  · exact FacP27.primeP4322025656906993981493962363

private theorem hprime_6652 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (94747, 1), (11690531, 1), (456834823, 1), (4132618709069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP94747
  · exact FacP8.primeP11690531
  · exact FacP11.primeP456834823
  · exact FacP16.primeP4132618709069

private theorem hprime_6653 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1351069, 1), (1547564796786504572217265961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1351069
  · exact FacP27.primeP1547564796786504572217265961

private theorem hprime_6654 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (60774359, 1), (1186291587534645137927299, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP9.primeP60774359
  · exact FacP25.primeP1186291587534645137927299

private theorem hprime_6655 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (306169, 1), (705437, 1), (158681931289231157833, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP4.primeP306169
  · exact FacP5.primeP705437
  · exact FacP23.primeP158681931289231157833

private theorem hprime_6656 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (3617, 1), (243197, 1), (26116327837971679431451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3617
  · exact FacP4.primeP243197
  · exact FacP24.primeP26116327837971679431451

private theorem hprime_6657 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (122202727, 1), (42439160616520292229719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP10.primeP122202727
  · exact FacP24.primeP42439160616520292229719

private theorem hprime_6658 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 3), (53, 1), (52082137, 1), (8166627386902936242289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP9.primeP52082137
  · exact FacP24.primeP8166627386902936242289

private theorem hprime_6659 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (733, 1), (122880648557, 1), (1008548599882843543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP733
  · exact FacP14.primeP122880648557
  · exact FacP21.primeP1008548599882843543

private theorem hprime_6660 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (18772459227583267, 1), (111292565476725817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP20.primeP18772459227583267
  · exact FacP20.primeP111292565476725817

private theorem hprime_6661 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (2248268801, 1), (4204333788848454365659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP12.primeP2248268801
  · exact FacP24.primeP4204333788848454365659

private theorem hprime_6662 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (595271, 1), (3509052641446567900266976609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP595271
  · exact FacP27.primeP3509052641446567900266976609

private theorem hprime_6663 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (4561, 1), (18310727, 1), (2976697733, 1), (25524233473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP4561
  · exact FacP8.primeP18310727
  · exact FacP12.primeP2976697733
  · exact FacP13.primeP25524233473

private theorem hprime_6664 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (521, 1), (481141, 1), (165668911, 1), (50286827015735029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP521
  · exact FacP5.primeP481141
  · exact FacP10.primeP165668911
  · exact FacP20.primeP50286827015735029

private theorem hprime_6665 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (2899483, 1), (34605749, 1), (312932803, 1), (801291973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP7.primeP2899483
  · exact FacP9.primeP34605749
  · exact FacP10.primeP312932803
  · exact FacP11.primeP801291973

private theorem hprime_6666 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (1013, 1), (9080895399847530893144040259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP0.primeP1013
  · exact FacP27.primeP9080895399847530893144040259

private theorem hprime_6667 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (13789, 1), (385159, 1), (56165327256262872956827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP13789
  · exact FacP4.primeP385159
  · exact FacP24.primeP56165327256262872956827

private theorem hprime_6668 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (765461, 1), (73147709, 1), (329979737971107347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP5.primeP765461
  · exact FacP9.primeP73147709
  · exact FacP21.primeP329979737971107347

private theorem hprime_6669 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1223, 1), (144161, 1), (147201319, 1), (80441238197492437, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1223
  · exact FacP3.primeP144161
  · exact FacP10.primeP147201319
  · exact FacP20.primeP80441238197492437

private theorem hprime_6670 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (947, 1), (608117, 1), (43670840944581213909067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP947
  · exact FacP5.primeP608117
  · exact FacP24.primeP43670840944581213909067

private theorem hprime_6671 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (347, 1), (182887, 1), (2930593, 1), (229034811899956193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP4.primeP182887
  · exact FacP7.primeP2930593
  · exact FacP20.primeP229034811899956193

private theorem hprime_6672 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (599, 1), (223131424593053, 1), (363162590129579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP599
  · exact FacP18.primeP223131424593053
  · exact FacP18.primeP363162590129579

private theorem hprime_6673 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (83, 1), (5303, 1), (58143009015180779436719381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP83
  · exact FacP0.primeP5303
  · exact FacP26.primeP58143009015180779436719381

private theorem hprime_6674 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (641051, 1), (3139383749195580698061007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP5.primeP641051
  · exact FacP25.primeP3139383749195580698061007

private theorem hprime_6675 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (281, 1), (63409, 1), (15759378307, 1), (1061444416395479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP2.primeP63409
  · exact FacP13.primeP15759378307
  · exact FacP18.primeP1061444416395479

private theorem hprime_6676 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (41, 1), (53, 1), (2928739279919260206144851764733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP29.primeP2928739279919260206144851764733

private theorem hprime_6677 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (19751, 1), (129593, 1), (3090466619, 1), (1026020845781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP1.primeP19751
  · exact FacP3.primeP129593
  · exact FacP12.primeP3090466619
  · exact FacP15.primeP1026020845781

private theorem hprime_6678 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (89, 1), (1330677098159, 1), (288718702707353119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP89
  · exact FacP15.primeP1330677098159
  · exact FacP21.primeP288718702707353119

private theorem hprime_6679 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (41838107, 1), (209317639, 1), (8212336872379567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP9.primeP41838107
  · exact FacP10.primeP209317639
  · exact FacP19.primeP8212336872379567

private theorem hprime_6680 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (1951, 1), (7841, 1), (22811, 1), (1837481, 1), (13167150525187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP1951
  · exact FacP0.primeP7841
  · exact FacP1.primeP22811
  · exact FacP6.primeP1837481
  · exact FacP16.primeP13167150525187

private theorem hprime_6681 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2085059372862808181093104949615089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2085059372862808181093104949615089

private theorem hprime_6682 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (3989, 1), (24470243429, 1), (736562870854626811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP3989
  · exact FacP13.primeP24470243429
  · exact FacP21.primeP736562870854626811

private theorem hprime_6683 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (197, 1), (2437, 1), (140088298031457229940851951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP2437
  · exact FacP26.primeP140088298031457229940851951

private theorem hprime_6684 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (156346997, 1), (13334575804647284072729537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP156346997
  · exact FacP26.primeP13334575804647284072729537

private theorem hprime_6685 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1483, 1), (532621, 1), (2639223636482770286273123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1483
  · exact FacP5.primeP532621
  · exact FacP25.primeP2639223636482770286273123

private theorem hprime_6686 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (277, 1), (1249, 1), (88651, 1), (144906296653319991947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP277
  · exact FacP0.primeP1249
  · exact FacP3.primeP88651
  · exact FacP23.primeP144906296653319991947

private theorem hprime_6687 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (10579013992098756040095545514187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP29.primeP10579013992098756040095545514187

private theorem hprime_6688 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (1049, 1), (13156562082840948284670150941, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP1049
  · exact FacP27.primeP13156562082840948284670150941

private theorem hprime_6689 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (751, 1), (16447, 1), (11410807, 1), (48151975198950703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP0.primeP751
  · exact FacP1.primeP16447
  · exact FacP8.primeP11410807
  · exact FacP20.primeP48151975198950703

private theorem hprime_6690 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (743, 1), (2401727, 1), (166757579376954293263357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP743
  · exact FacP6.primeP2401727
  · exact FacP25.primeP166757579376954293263357

private theorem hprime_6691 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (46834244713, 1), (44475851579449112459393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP46834244713
  · exact FacP24.primeP44475851579449112459393

private theorem hprime_6692 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (191, 1), (15907, 1), (23887, 1), (147209, 1), (2062657, 1), (10118306521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP1.primeP15907
  · exact FacP1.primeP23887
  · exact FacP3.primeP147209
  · exact FacP6.primeP2062657
  · exact FacP13.primeP10118306521

private theorem hprime_6693 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (128111, 1), (45527771, 1), (422773231, 1), (64972971913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP128111
  · exact FacP9.primeP45527771
  · exact FacP11.primeP422773231
  · exact FacP14.primeP64972971913

private theorem hprime_6694 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167352083, 1), (12444871040477832978901283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP167352083
  · exact FacP26.primeP12444871040477832978901283

private theorem hprime_6695 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (479, 1), (41557750030703, 1), (104610672125813507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP479
  · exact FacP17.primeP41557750030703
  · exact FacP20.primeP104610672125813507

private theorem hprime_6696 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (43, 1), (53, 1), (1621, 1), (757543, 1), (1714361367243811247167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP1621
  · exact FacP5.primeP757543
  · exact FacP23.primeP1714361367243811247167

private theorem hprime_6697 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1373, 1), (797747, 1), (1900692332232858878583169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1373
  · exact FacP5.primeP797747
  · exact FacP25.primeP1900692332232858878583169

private theorem hprime_6698 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (131, 1), (167, 1), (14797, 1), (72115465969, 1), (4693041213001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP167
  · exact FacP1.primeP14797
  · exact FacP14.primeP72115465969
  · exact FacP16.primeP4693041213001

private theorem hprime_6699 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1662869438071553, 1), (1251718083961795363, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP1662869438071553
  · exact FacP21.primeP1251718083961795363

private theorem hprime_6700 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (1777, 1), (1803946939, 1), (28226651438962244111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP1777
  · exact FacP11.primeP1803946939
  · exact FacP22.primeP28226651438962244111

private theorem hprime_6701 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (7103, 1), (15649, 1), (2674629626004068453717041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7103
  · exact FacP1.primeP15649
  · exact FacP25.primeP2674629626004068453717041

private theorem hprime_6702 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2080609817253783356772085085381009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2080609817253783356772085085381009

private theorem hprime_6703 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (262733460953633, 1), (7917880601006624033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP262733460953633
  · exact FacP22.primeP7917880601006624033

private theorem hprime_6704 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2287, 1), (5412047, 1), (24009896183965604662993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2287
  · exact FacP7.primeP5412047
  · exact FacP24.primeP24009896183965604662993

private theorem hprime_6705 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (13, 2), (253416352005567922465799748757, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP28.primeP253416352005567922465799748757

private theorem hprime_6706 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (273919, 1), (7593682646998566561324375931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP273919
  · exact FacP27.primeP7593682646998566561324375931

private theorem hprime_6707 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (64661, 1), (32167987744078037962948443919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP64661
  · exact FacP28.primeP32167987744078037962948443919

private theorem hprime_6708 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2607888649517087, 1), (797555085074244857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP2607888649517087
  · exact FacP21.primeP797555085074244857

private theorem hprime_6709 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (851273, 1), (46094273581692376255703381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP851273
  · exact FacP26.primeP46094273581692376255703381

private theorem hprime_6710 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2969, 1), (41200995928769192596505715083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP2969
  · exact FacP28.primeP41200995928769192596505715083

private theorem hprime_6711 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (109, 1), (76369, 1), (13147045854517600668295591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP3.primeP76369
  · exact FacP26.primeP13147045854517600668295591

private theorem hprime_6712 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (17149131361235466595555989029549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP17149131361235466595555989029549

private theorem hprime_6713 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5659, 1), (25583087018063, 1), (14360669963627167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5659
  · exact FacP17.primeP25583087018063
  · exact FacP19.primeP14360669963627167

private theorem hprime_6714 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (1487, 1), (2789, 1), (1216671366439, 1), (9580207346419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP1487
  · exact FacP0.primeP2789
  · exact FacP15.primeP1216671366439
  · exact FacP16.primeP9580207346419

private theorem hprime_6715 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (1297, 1), (29759, 1), (78079, 1), (489823, 1), (4034001506851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP0.primeP1297
  · exact FacP2.primeP29759
  · exact FacP3.primeP78079
  · exact FacP5.primeP489823
  · exact FacP16.primeP4034001506851

private theorem hprime_6716 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (382939568623, 1), (187128565366135406617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP15.primeP382939568623
  · exact FacP23.primeP187128565366135406617

private theorem hprime_6717 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2077870939148749359215585238884639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2077870939148749359215585238884639

private theorem hprime_6718 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (34596629, 1), (74913247, 1), (2233007828092417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP9.primeP34596629
  · exact FacP9.primeP74913247
  · exact FacP19.primeP2233007828092417

private theorem hprime_6719 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (83, 1), (47495800900042167784682150729, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP28.primeP47495800900042167784682150729

private theorem hprime_6720 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (593, 1), (51991, 1), (232597, 1), (1714300949, 1), (168977317501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP593
  · exact FacP2.primeP51991
  · exact FacP4.primeP232597
  · exact FacP11.primeP1714300949
  · exact FacP14.primeP168977317501

private theorem hprime_6721 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7236319, 1), (286985738863766620052472931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP7236319
  · exact FacP27.primeP286985738863766620052472931

private theorem hprime_6722 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (23006749, 1), (3924295882643984172285967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP8.primeP23006749
  · exact FacP25.primeP3924295882643984172285967

private theorem hprime_6723 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (849119, 1), (31530391, 1), (58282443675653646821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP849119
  · exact FacP9.primeP31530391
  · exact FacP22.primeP58282443675653646821

private theorem hprime_6724 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (5353680571, 1), (9308287669, 1), (2192901897269, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP12.primeP5353680571
  · exact FacP13.primeP9308287669
  · exact FacP16.primeP2192901897269

private theorem hprime_6725 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (167, 1), (367, 1), (1452300737, 1), (178050493825465733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP167
  · exact FacP0.primeP367
  · exact FacP11.primeP1452300737
  · exact FacP20.primeP178050493825465733

private theorem hprime_6726 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (210731, 1), (363939943, 1), (27067343613749914583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP210731
  · exact FacP10.primeP363939943
  · exact FacP22.primeP27067343613749914583

private theorem hprime_6727 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (188042587, 1), (11039242458337643360987507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP188042587
  · exact FacP26.primeP11039242458337643360987507

private theorem hprime_6728 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1888104989, 1), (1099392459771088750551281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP1888104989
  · exact FacP25.primeP1099392459771088750551281

private theorem hprime_6729 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (41, 1), (53, 1), (257, 1), (3192529, 1), (43012699, 1), (62370271983779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP7.primeP3192529
  · exact FacP9.primeP43012699
  · exact FacP17.primeP62370271983779

private theorem hprime_6730 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5821, 1), (23138785331, 1), (15408407480356661359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5821
  · exact FacP13.primeP23138785331
  · exact FacP22.primeP15408407480356661359

private theorem hprime_6731 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (23899747, 1), (400145537096454392307041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP8.primeP23899747
  · exact FacP25.primeP400145537096454392307041

private theorem hprime_6732 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (27043, 1), (47320087, 1), (4023685896223980583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP27043
  · exact FacP9.primeP47320087
  · exact FacP21.primeP4023685896223980583

private theorem hprime_6733 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2074935596320195441503818531492539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2074935596320195441503818531492539

private theorem hprime_6734 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (765690641, 1), (387082416726834712672697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP765690641
  · exact FacP25.primeP387082416726834712672697

private theorem hprime_6735 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1122529, 1), (42919581947761, 1), (43050406933081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1122529
  · exact FacP17.primeP42919581947761
  · exact FacP17.primeP43050406933081

private theorem hprime_6736 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (8282065309241, 1), (13180435514288402221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP16.primeP8282065309241
  · exact FacP22.primeP13180435514288402221

private theorem hprime_6737 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1217, 1), (1704177517514153307097348127627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1217
  · exact FacP28.primeP1704177517514153307097348127627

private theorem hprime_6738 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (296266444210223678071708642244587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP296266444210223678071708642244587

private theorem hprime_6739 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2073706542318473739016189565189189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2073706542318473739016189565189189

private theorem hprime_6740 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (6553, 1), (303001207, 1), (2073263519635460221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP0.primeP6553
  · exact FacP10.primeP303001207
  · exact FacP21.primeP2073263519635460221

private theorem hprime_6741 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (487, 1), (15369939185605423732030652791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP487
  · exact FacP27.primeP15369939185605423732030652791

private theorem hprime_6742 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (15175252147665133, 1), (136621816476693523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP15175252147665133
  · exact FacP20.primeP136621816476693523

private theorem hprime_6743 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2073151605022729584270199040972089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2073151605022729584270199040972089

private theorem hprime_6744 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (47138057, 1), (70589891, 1), (1652503205212891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP9.primeP47138057
  · exact FacP9.primeP70589891
  · exact FacP19.primeP1652503205212891

private theorem hprime_6745 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (503, 1), (14011, 1), (78277, 1), (83233, 1), (5176937, 1), (21379157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP0.primeP503
  · exact FacP1.primeP14011
  · exact FacP3.primeP78277
  · exact FacP3.primeP83233
  · exact FacP7.primeP5176937
  · exact FacP8.primeP21379157

private theorem hprime_6746 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (31, 3), (53, 1), (331, 1), (454409, 1), (27211182190137250843, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP5.primeP454409
  · exact FacP22.primeP27211182190137250843

private theorem hprime_6747 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (311, 1), (2111, 1), (85627, 1), (33667840277, 1), (156449931853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP0.primeP2111
  · exact FacP3.primeP85627
  · exact FacP13.primeP33667840277
  · exact FacP14.primeP156449931853

private theorem hprime_6748 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (151, 1), (1049, 1), (1321, 1), (36343, 1), (10392983, 1), (175993119811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP151
  · exact FacP0.primeP1049
  · exact FacP0.primeP1321
  · exact FacP2.primeP36343
  · exact FacP8.primeP10392983
  · exact FacP14.primeP175993119811

private theorem hprime_6749 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (30079729, 1), (68894215713213611196186391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP30079729
  · exact FacP26.primeP68894215713213611196186391

private theorem hprime_6750 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (8669, 1), (55763, 1), (893578951, 1), (685307779187071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8669
  · exact FacP2.primeP55763
  · exact FacP11.primeP893578951
  · exact FacP18.primeP685307779187071

private theorem hprime_6751 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (295989011367410004289369179595877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP295989011367410004289369179595877

private theorem hprime_6752 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1283, 1), (78987729265409, 1), (20442664824205997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1283
  · exact FacP17.primeP78987729265409
  · exact FacP20.primeP20442664824205997

private theorem hprime_6753 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (131, 1), (337, 1), (562579728707, 1), (2875681884146899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP337
  · exact FacP15.primeP562579728707
  · exact FacP19.primeP2875681884146899

private theorem hprime_6754 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (295790924617910975439949117773427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP295790924617910975439949117773427

private theorem hprime_6755 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (5591, 1), (16098698927596377295643840923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP5591
  · exact FacP27.primeP16098698927596377295643840923

private theorem hprime_6756 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 2), (9288264341, 1), (59893629680952722719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP13.primeP9288264341
  · exact FacP22.primeP59893629680952722719

private theorem hprime_6757 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (263, 1), (379, 1), (71849, 1), (14535841, 1), (36080097510073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP0.primeP379
  · exact FacP3.primeP71849
  · exact FacP8.primeP14535841
  · exact FacP17.primeP36080097510073

private theorem hprime_6758 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (66089, 1), (44324723, 1), (2045746319, 1), (345307975973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP66089
  · exact FacP9.primeP44324723
  · exact FacP12.primeP2045746319
  · exact FacP15.primeP345307975973

private theorem hprime_6759 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7592477, 1), (120543119, 1), (1437604097, 1), (1572661099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP7592477
  · exact FacP10.primeP120543119
  · exact FacP11.primeP1437604097
  · exact FacP11.primeP1572661099

private theorem hprime_6760 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (29053729, 1), (71203072765672769500187321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP29053729
  · exact FacP26.primeP71203072765672769500187321

private theorem hprime_6761 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2068635594278083928401257289373509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2068635594278083928401257289373509

private theorem hprime_6762 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (123675829, 1), (2389421740299208897511513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP123675829
  · exact FacP25.primeP2389421740299208897511513

private theorem hprime_6763 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (19, 1), (31, 1), (7907, 1), (174101, 1), (2862551561, 1), (725139996661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP7907
  · exact FacP4.primeP174101
  · exact FacP12.primeP2862551561
  · exact FacP15.primeP725139996661

private theorem hprime_6764 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (383, 1), (36013, 1), (45841, 1), (138778631, 1), (177203748247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP2.primeP36013
  · exact FacP2.primeP45841
  · exact FacP10.primeP138778631
  · exact FacP14.primeP177203748247

private theorem hprime_6765 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6829, 1), (25309, 1), (164117, 1), (72906343989776563897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6829
  · exact FacP1.primeP25309
  · exact FacP4.primeP164117
  · exact FacP22.primeP72906343989776563897

private theorem hprime_6766 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (5479, 1), (16406103849474665784592965977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP5479
  · exact FacP27.primeP16406103849474665784592965977

private theorem hprime_6767 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (113, 1), (39600263016653, 1), (27176957978129803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP17.primeP39600263016653
  · exact FacP20.primeP27176957978129803

private theorem hprime_6768 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (631, 1), (159853, 1), (1576580483049384986402101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP631
  · exact FacP3.primeP159853
  · exact FacP25.primeP1576580483049384986402101

private theorem hprime_6769 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (18982297, 1), (3003631382833, 1), (5178846746537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP18982297
  · exact FacP16.primeP3003631382833
  · exact FacP16.primeP5178846746537

private theorem hprime_6770 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (149, 1), (349, 1), (41947, 1), (383099, 1), (85278264245970347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP349
  · exact FacP2.primeP41947
  · exact FacP4.primeP383099
  · exact FacP20.primeP85278264245970347

private theorem hprime_6771 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (338583979, 1), (6103588542326061848715191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP338583979
  · exact FacP26.primeP6103588542326061848715191

private theorem hprime_6772 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (24097, 1), (487741, 1), (175812403992498001001717, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP24097
  · exact FacP5.primeP487741
  · exact FacP25.primeP175812403992498001001717

private theorem hprime_6773 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (19458701107471, 1), (106156480257767275129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP19458701107471
  · exact FacP23.primeP106156480257767275129

private theorem hprime_6774 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2683, 1), (5639, 1), (19503591662439917183000651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2683
  · exact FacP0.primeP5639
  · exact FacP26.primeP19503591662439917183000651

private theorem hprime_6775 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 2), (36469, 1), (47048453393, 1), (783010425614471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP2.primeP36469
  · exact FacP14.primeP47048453393
  · exact FacP18.primeP783010425614471

private theorem hprime_6776 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (821, 1), (1153, 1), (2181247142283034618374870703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP821
  · exact FacP0.primeP1153
  · exact FacP27.primeP2181247142283034618374870703

private theorem hprime_6777 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (81799, 1), (71299519, 1), (353991492391981739639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP81799
  · exact FacP9.primeP71299519
  · exact FacP23.primeP353991492391981739639

private theorem hprime_6778 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (61, 1), (63703, 1), (661987, 1), (25882728168045349789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP2.primeP63703
  · exact FacP5.primeP661987
  · exact FacP22.primeP25882728168045349789

private theorem hprime_6779 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (191, 1), (6287, 1), (1840366799, 1), (133397733310094119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP6287
  · exact FacP12.primeP1840366799
  · exact FacP20.primeP133397733310094119

private theorem hprime_6780 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (479, 1), (599, 1), (7191570783788466581282435509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP479
  · exact FacP0.primeP599
  · exact FacP27.primeP7191570783788466581282435509

private theorem hprime_6781 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (383, 1), (11027, 1), (22828711, 1), (21400073509879925039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP1.primeP11027
  · exact FacP8.primeP22828711
  · exact FacP22.primeP21400073509879925039

private theorem hprime_6782 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3547, 1), (365063, 1), (1593060389697923395338899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3547
  · exact FacP4.primeP365063
  · exact FacP25.primeP1593060389697923395338899

private theorem hprime_6783 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (31, 1), (53, 1), (61, 1), (7363589, 1), (1113833337112893607927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP7.primeP7363589
  · exact FacP23.primeP1113833337112893607927

private theorem hprime_6784 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (32057, 1), (1706437, 1), (240158804386767325043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP2.primeP32057
  · exact FacP6.primeP1706437
  · exact FacP23.primeP240158804386767325043

private theorem hprime_6785 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 2), (2579911, 1), (670884423804131497464949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP6.primeP2579911
  · exact FacP25.primeP670884423804131497464949

private theorem hprime_6786 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (431, 1), (907, 1), (3041, 1), (6173702986449466520137, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP0.primeP431
  · exact FacP0.primeP907
  · exact FacP0.primeP3041
  · exact FacP24.primeP6173702986449466520137

private theorem hprime_6787 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (359, 1), (3037, 1), (145494126459043612420741321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP0.primeP3037
  · exact FacP26.primeP145494126459043612420741321

private theorem hprime_6788 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (89651712855816185605774691870483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP89651712855816185605774691870483

private theorem hprime_6789 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (193, 1), (56833657894179667863138156647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP193
  · exact FacP28.primeP56833657894179667863138156647

private theorem hprime_6790 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (53773666902213687390662073566521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP53773666902213687390662073566521

private theorem hprime_6791 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (244528429, 1), (35073378239, 1), (1220126911277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP10.primeP244528429
  · exact FacP13.primeP35073378239
  · exact FacP15.primeP1220126911277

private theorem hprime_6792 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (89, 1), (3308822640643407198749206694033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP29.primeP3308822640643407198749206694033

private theorem hprime_6793 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (2564094587, 1), (19605083348011752857767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP12.primeP2564094587
  · exact FacP24.primeP19605083348011752857767

private theorem hprime_6794 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (25261, 1), (321679, 1), (14917274139752894081993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP1.primeP25261
  · exact FacP4.primeP321679
  · exact FacP24.primeP14917274139752894081993

private theorem hprime_6795 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (197, 1), (33424800869203, 1), (24072705673327483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP17.primeP33424800869203
  · exact FacP20.primeP24072705673327483

private theorem hprime_6796 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (33469, 1), (79290855384071, 1), (776403532170991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP33469
  · exact FacP17.primeP79290855384071
  · exact FacP18.primeP776403532170991

private theorem hprime_6797 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2059934406223988697494715491348909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2059934406223988697494715491348909

private theorem hprime_6798 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (294208617625812317354975253849827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP294208617625812317354975253849827

private theorem hprime_6799 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (28817, 1), (90480004969, 1), (34338597794285341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP2.primeP28817
  · exact FacP14.primeP90480004969
  · exact FacP20.primeP34338597794285341

def facTablePart_16 : List BandCFacEntry := [
  { C := 3380195, D := 1824768, P := 2129438275351, Q := 1972284437760, lo := 1116530, hi := 2233056, k := 6446694805915, N0 := 51810049943841788116770757834469789285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (3139461761, 1), (4097840740479153626657, 1)], hprime := hprime_6400, heq := rfl },
  { C := 3380195, D := 1824768, P := 2129378287513, Q := 1972228876800, lo := 1116695, hi := 2233386, k := 6445561159765, N0 := 51807130923893827398630318462503608235, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (34700687411021, 1), (384537166049258669, 1)], hprime := hprime_6401, heq := rfl },
  { C := 3380195, D := 1824768, P := 2129258311837, Q := 1972117754880, lo := 1117025, hi := 2234046, k := 6443293867465, N0 := 51801293130694758363089058176849543735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (733, 1), (729877, 1), (4015130655162858847633229, 1)], hprime := hprime_6402, heq := rfl },
  { C := 3380195, D := 1824768, P := 1817401538021, Q := 1683274844160, lo := 11172545, hi := 22345086, k := 549845415665, N0 := 37738560584227131817765632714029451535, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (12930857, 1), (280188911749, 1), (8149743535621, 1)], hprime := hprime_6403, heq := rfl },
  { C := 3380195, D := 1824768, P := 2128798405079, Q := 1971691787520, lo := 1118292, hi := 2236581, k := 6434602580315, N0 := 51778917970594633565612847668353861285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (197, 1), (42829, 1), (8209181355708411294684953, 1)], hprime := hprime_6404, heq := rfl },
  { C := 3380195, D := 1824768, P := 2128738417241, Q := 1971636226560, lo := 1118457, hi := 2236912, k := 6433468934165, N0 := 51775999827791036938991051703599405035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (27031, 1), (19556123, 1), (4061592563457940941293, 1)], hprime := hprime_6405, heq := rfl },
  { C := 3380195, D := 1824768, P := 2128658433457, Q := 1971562145280, lo := 1118678, hi := 2237353, k := 6431957405965, N0 := 51772109098636461200175125914145173235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (10625743923580453, 1), (11885031159714589, 1)], hprime := hprime_6406, heq := rfl },
  { C := 3380195, D := 1824768, P := 2128598445619, Q := 1971506584320, lo := 1118844, hi := 2237685, k := 6430823759815, N0 := 51769191147708194218573033194718281785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (55619, 1), (123457, 1), (312640486349616744269473, 1)], hprime := hprime_6407, heq := rfl },
  { C := 3380195, D := 1824768, P := 2128538457781, Q := 1971451023360, lo := 1119010, hi := 2238016, k := 6429690113665, N0 := 51766273279012211370550813294717489535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (247781167, 1), (9283202081, 1), (1179823527437, 1)], hprime := hprime_6408, heq := rfl },
  { C := 3380195, D := 1824768, P := 2128378490213, Q := 1971302860800, lo := 1119452, hi := 2238901, k := 6426667057265, N0 := 51758492697847423984437605123020750735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (521, 1), (5927, 1), (53206771, 1), (13063357140497217577, 1)], hprime := hprime_6409, heq := rfl },
  { C := 3380195, D := 1824768, P := 2128298506429, Q := 1971228779520, lo := 1119673, hi := 2239343, k := 6425155529065, N0 := 51754602626551121314260661888975312535, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (28019, 1), (65917541, 1), (851675491, 1), (33277452841, 1)], hprime := hprime_6410, heq := rfl },
  { C := 3380195, D := 1824768, P := 2128258514537, Q := 1971191738880, lo := 1119784, hi := 2239564, k := 6424399764965, N0 := 51752657645724492734892105484903326235, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (1713424877, 1), (25561376816607795801293, 1)], hprime := hprime_6411, heq := rfl },
  { C := 3380195, D := 1824768, P := 2128238518591, Q := 1971173218560, lo := 1119839, hi := 2239675, k := 6424021882915, N0 := 51751685169016559134137806086105016285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (22714141, 1), (75163219, 1), (43344853887207949, 1)], hprime := hprime_6412, heq := rfl },
  { C := 3380195, D := 1824768, P := 2128078551023, Q := 1971025056000, lo := 1120282, hi := 2240561, k := 6420998826515, N0 := 51743905684282226862422902173422933485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (43, 1), (53, 1), (1033, 1), (175828153, 1), (8862434845691040067, 1)], hprime := hprime_6413, heq := rfl },
  { C := 3380195, D := 1824768, P := 2127998567239, Q := 1970950974720, lo := 1120504, hi := 2241005, k := 6419487298315, N0 := 51740016161201151749445111068884823285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (4567079984900897, 1), (20425506754314689, 1)], hprime := hprime_6414, heq := rfl },
  { C := 3380195, D := 1824768, P := 2127938579401, Q := 1970895413760, lo := 1120670, hi := 2241337, k := 6418353652165, N0 := 51737099114828010237221619363145023035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6643829, 1), (322921054536356838857416021, 1)], hprime := hprime_6415, heq := rfl },
  { C := 3380195, D := 1824768, P := 2127838599671, Q := 1970802812160, lo := 1120947, hi := 2241892, k := 6416464241915, N0 := 51732237553611183569248850563414465285, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (263, 1), (42773, 1), (2095593990544812524058151, 1)], hprime := hprime_6416, heq := rfl },
  { C := 3380195, D := 1824768, P := 2127578652373, Q := 1970562048000, lo := 1121669, hi := 2243335, k := 6411551775265, N0 := 51719598563467127969057998336654304735, pe := [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (209838326657, 1), (41379583160386103491, 1)], hprime := hprime_6417, heq := rfl },
  { C := 3380195, D := 1824768, P := 2127478672643, Q := 1970469446400, lo := 1121947, hi := 2243891, k := 6409662365015, N0 := 51714737824573142636883957731184738985, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (131, 1), (1453, 1), (758729, 1), (3777932029, 1), (95866190633, 1)], hprime := hprime_6418, heq := rfl },
  { C := 3380195, D := 1824768, P := 2127338701021, Q := 1970339804160, lo := 1122337, hi := 2244670, k := 6407017190665, N0 := 51707933173872222461879707374182476535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (131, 1), (8713, 1), (60661, 1), (3719563, 1), (287098828688549, 1)], hprime := hprime_6419, heq := rfl },
  { C := 3380195, D := 1824768, P := 1817261566399, Q := 1683145201920, lo := 11225688, hi := 22451373, k := 547200241315, N0 := 37732747737105146749607457455209640285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (145753, 1), (625833465073, 1), (206669690267917, 1)], hprime := hprime_6420, heq := rfl },
  { C := 3380195, D := 1824768, P := 1817221574507, Q := 1683108161280, lo := 11240967, hi := 22481930, k := 546444477215, N0 := 37731087005874006577999280200687221985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12541, 1), (124761297580879377728545391479, 1)], hprime := hprime_6421, heq := rfl },
  { C := 3380195, D := 1824768, P := 2126578855073, Q := 1969636032000, lo := 1124456, hi := 2248909, k := 6392657672765, N0 := 51671001453562791344801694710221047235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (227, 1), (1249, 1), (9319, 1), (6276901, 1), (18456896901738671, 1)], hprime := hprime_6422, heq := rfl },
  { C := 3380195, D := 1824768, P := 1817201578561, Q := 1683089640960, lo := 11248622, hi := 22497240, k := 546066595165, N0 := 37730256653963817181125170376663696035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (668096209998001, 1), (180144137296737893, 1)], hprime := hprime_6423, heq := rfl },
  { C := 3380195, D := 1824768, P := 2126398891559, Q := 1969469349120, lo := 1124959, hi := 2249915, k := 6389256734315, N0 := 51662256399632392693041808230532987285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (53347018989613, 1), (40158358090965753043, 1)], hprime := hprime_6424, heq := rfl },
  { C := 3380195, D := 1824768, P := 2126338903721, Q := 1969413788160, lo := 1125127, hi := 2250251, k := 6388123088165, N0 := 51659341546120161409614925042822499035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1033814201630711, 1), (2072140056931930319, 1)], hprime := hprime_6425, heq := rfl },
  { C := 3380195, D := 1824768, P := 2126278915883, Q := 1969358227200, lo := 1125295, hi := 2250587, k := 6386989442015, N0 := 51656426774840214259767914674538109985, pe := [(5, 1), (7, 1), (13, 3), (17, 1), (53, 1), (113, 1), (3361, 1), (40903, 1), (54983, 1), (872912914518899, 1)], hprime := hprime_6426, heq := rfl },
  { C := 3380195, D := 1824768, P := 2126258919937, Q := 1969339706880, lo := 1125351, hi := 2250699, k := 6386611559965, N0 := 51655455202687406128392216289426891235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (31970845669653436814512684115867, 1)], hprime := hprime_6427, heq := rfl },
  { C := 3380195, D := 1824768, P := 2126078956423, Q := 1969173024000, lo := 1125855, hi := 2251707, k := 6383210621515, N0 := 51646711464473553613910294920556418485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2141684074827847962426302920197239, 1)], hprime := hprime_6428, heq := rfl },
  { C := 3380195, D := 1824768, P := 2125898992909, Q := 1969006341120, lo := 1126360, hi := 2252717, k := 6379809683065, N0 := 51637968466350258301647228926520838535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2141321520478965718500818118454109, 1)], hprime := hprime_6429, heq := rfl },
  { C := 3380195, D := 1824768, P := 2125839005071, Q := 1968950780160, lo := 1126528, hi := 2253054, k := 6378676036915, N0 := 51635054298107061464719285900694510285, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (4973, 1), (265987, 1), (39481590947058513924449, 1)], hprime := hprime_6430, heq := rfl },
  { C := 3380195, D := 1824768, P := 1817141590723, Q := 1683034080000, lo := 11271650, hi := 22543298, k := 544932949015, N0 := 37727765653054771746222756117543850985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (719, 1), (119923, 1), (4693476709, 1), (10200197194777, 1)], hprime := hprime_6431, heq := rfl },
  { C := 3380195, D := 1824768, P := 2125499073989, Q := 1968635934720, lo := 1127484, hi := 2254965, k := 6372252042065, N0 := 51618542231338757467525206454616079535, pe := [(5, 1), (7, 1), (13, 2), (43, 1), (53, 1), (12301, 1), (311290769301457855686243751, 1)], hprime := hprime_6432, heq := rfl },
  { C := 3380195, D := 1824768, P := 2125439086151, Q := 1968580373760, lo := 1127653, hi := 2255302, k := 6371118395915, N0 := 51615628611310788187796415558297079285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (214499, 1), (9978578604701315242089981341, 1)], hprime := hprime_6433, heq := rfl },
  { C := 3380195, D := 1824768, P := 2125359102367, Q := 1968506292480, lo := 1127878, hi := 2255752, k := 6369606867715, N0 := 51611743912523715578171163193423455485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (784939, 1), (7194260342091888376771319, 1)], hprime := hprime_6434, heq := rfl },
  { C := 3380195, D := 1824768, P := 2125299114529, Q := 1968450731520, lo := 1128047, hi := 2256090, k := 6368473221565, N0 := 51608830484371075943462075542432020035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (28451743, 1), (3958897642807910921346677, 1)], hprime := hprime_6435, heq := rfl },
  { C := 3380195, D := 1824768, P := 2125179138853, Q := 1968339609600, lo := 1128385, hi := 2256766, k := 6366205929265, N0 := 51603003874762649074783518698727446735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (479, 1), (863, 1), (6053, 1), (70528819, 1), (1732232099764093, 1)], hprime := hprime_6436, heq := rfl },
  { C := 3380195, D := 1824768, P := 2125139146961, Q := 1968302568960, lo := 1128497, hi := 2256992, k := 6365450165165, N0 := 51601061744655203792850553368093566035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (9323, 1), (475151, 1), (1743830505255716635129, 1)], hprime := hprime_6437, heq := rfl },
  { C := 3380195, D := 1824768, P := 2124639248311, Q := 1967839560960, lo := 1129909, hi := 2259815, k := 6356003113915, N0 := 51576788202022792777933717463648777285, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (6154333, 1), (272149071001, 1), (29696873208161, 1)], hprime := hprime_6438, heq := rfl },
  { C := 3380195, D := 1824768, P := 2124579260473, Q := 1967784000000, lo := 1130079, hi := 2260154, k := 6354869467765, N0 := 51573875760657562746183103645770532235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (125803748608158365543006192498617, 1)], hprime := hprime_6439, heq := rfl },
  { C := 3380195, D := 1824768, P := 2124359305067, Q := 1967580276480, lo := 1130701, hi := 2261399, k := 6350712765215, N0 := 51563197512527927994836431546418037985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (61, 1), (191, 1), (19073, 1), (16548296747, 1), (18756654102149, 1)], hprime := hprime_6440, heq := rfl },
  { C := 3380195, D := 1824768, P := 2124239329391, Q := 1967469154560, lo := 1131041, hi := 2262079, k := 6348445472915, N0 := 51557373479531070644993889711397906285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (149, 1), (844050300160315036132119095923, 1)], hprime := hprime_6441, heq := rfl },
  { C := 3380195, D := 1824768, P := 2124179341553, Q := 1967413593600, lo := 1131211, hi := 2262419, k := 6347311826765, N0 := 51554461586381068170442428023026989235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (5981, 1), (3751689386213, 1), (3285339947366597, 1)], hprime := hprime_6442, heq := rfl },
  { C := 3380195, D := 1824768, P := 2124099357769, Q := 1967339512320, lo := 1131438, hi := 2262873, k := 6345800298565, N0 := 51550579190097951301053614602084143035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (44279, 1), (9541157, 1), (5059964110075194200003, 1)], hprime := hprime_6443, heq := rfl },
  { C := 3380195, D := 1824768, P := 2124039369931, Q := 1967283951360, lo := 1131608, hi := 2263213, k := 6344666652415, N0 := 51547667488823278471521856159040790785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2554330741, 1), (836844222364329744653999, 1)], hprime := hprime_6444, heq := rfl },
  { C := 3380195, D := 1824768, P := 1817021615047, Q := 1682922958080, lo := 11317997, hi := 22635991, k := 542665656715, N0 := 37722783897933533277157546057582458485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (3185920814590772683096275869029, 1)], hprime := hprime_6445, heq := rfl },
  { C := 3380195, D := 1824768, P := 2123939390201, Q := 1967191349760, lo := 1131892, hi := 2263781, k := 6342777242165, N0 := 51542814836103899608035309463804313035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (282729241, 1), (762570096683, 1), (762582817631, 1)], hprime := hprime_6446, heq := rfl },
  { C := 3380195, D := 1824768, P := 2123799418579, Q := 1967061707520, lo := 1132290, hi := 2264576, k := 6340132067815, N0 := 51536021506047428489193550581128373785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (2741, 1), (4135357, 1), (5993271041, 1), (130533089747, 1)], hprime := hprime_6447, heq := rfl },
  { C := 3380195, D := 1824768, P := 2123759426687, Q := 1967024666880, lo := 1132403, hi := 2264804, k := 6339376303715, N0 := 51534080636835006588818635148361347485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 2), (574311610722171777887707346359, 1)], hprime := hprime_6448, heq := rfl },
  { C := 3380195, D := 1824768, P := 2123679442903, Q := 1966950585600, lo := 1132631, hi := 2265258, k := 6337864775515, N0 := 51530199008053208299508634708728760485, pe := [(5, 1), (7, 1), (13, 2), (53, 2), (44431627, 1), (190094063, 1), (367193142320651, 1)], hprime := hprime_6449, heq := rfl },
  { C := 3380195, D := 1824768, P := 2123399499659, Q := 1966691301120, lo := 1133427, hi := 2266852, k := 6332574426815, N0 := 51516614458568892157041852641980094785, pe := [(5, 1), (7, 1), (13, 1), (19, 2), (23, 1), (53, 1), (200457463, 1), (1283520415147644390131, 1)], hprime := hprime_6450, heq := rfl },
  { C := 3380195, D := 1824768, P := 2123259528037, Q := 1966561658880, lo := 1133826, hi := 2267650, k := 6329929252465, N0 := 51509822855390387843377422967252238735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9415339, 1), (1630134853, 1), (139169252858885267, 1)], hprime := hprime_6451, heq := rfl },
  { C := 3380195, D := 1824768, P := 2123099560469, Q := 1966413496320, lo := 1134283, hi := 2268562, k := 6326906196065, N0 := 51502061571401610470674369754213445535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (631, 1), (8545200417829, 1), (396082573553933191, 1)], hprime := hprime_6452, heq := rfl },
  { C := 3380195, D := 1824768, P := 1816921635317, Q := 1682830356480, lo := 11356916, hi := 22713828, k := 540776246465, N0 := 37718632686597813849986149066972156735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (61981, 1), (111169138138862396328712547, 1)], hprime := hprime_6453, heq := rfl },
  { C := 3380195, D := 1824768, P := 2122539673981, Q := 1965894927360, lo := 1135883, hi := 2271763, k := 6316325498665, N0 := 51474901682448801146686561396439224535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (569, 1), (79181318393, 1), (45687196377667921, 1)], hprime := hprime_6454, heq := rfl },
  { C := 3380195, D := 1824768, P := 2122499682089, Q := 1965857886720, lo := 1135998, hi := 2271992, k := 6315569734565, N0 := 51472961964488357116429865435637587035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (158892607, 1), (433337735259094413620377, 1)], hprime := hprime_6455, heq := rfl },
  { C := 3380195, D := 1824768, P := 2122379706413, Q := 1965746764800, lo := 1136341, hi := 2272680, k := 6313302442265, N0 := 51467143029893116048539438405035605735, pe := [(5, 1), (7, 3), (13, 2), (53, 1), (397, 1), (5685403, 1), (1484402240894964913567, 1)], hprime := hprime_6456, heq := rfl },
  { C := 3380195, D := 1824768, P := 2121999783439, Q := 1965394878720, lo := 1137431, hi := 2274860, k := 6306122683315, N0 := 51448718573693461747466396654095838285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (18097, 1), (40387, 1), (9753169, 1), (299290798996243349, 1)], hprime := hprime_6457, heq := rfl },
  { C := 3380195, D := 1824768, P := 2121959791547, Q := 1965357838080, lo := 1137546, hi := 2275090, k := 6305366919215, N0 := 51446779349126722518688937609850795985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (6563, 1), (46437676512637593051879360479, 1)], hprime := hprime_6458, heq := rfl },
  { C := 3380195, D := 1824768, P := 2121839815871, Q := 1965246716160, lo := 1137891, hi := 2275779, k := 6303099626915, N0 := 51440961894712595855236221328918600285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (39625627, 1), (32719398311, 1), (1645282046921147, 1)], hprime := hprime_6459, heq := rfl },
  { C := 3380195, D := 1824768, P := 2121659852357, Q := 1965080033280, lo := 1138409, hi := 2276815, k := 6299698688465, N0 := 51432236329833536861906193053216050735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (196831, 1), (1834191119549, 1), (39123086463281, 1)], hprime := hprime_6460, heq := rfl },
  { C := 3380195, D := 1824768, P := 2121639856411, Q := 1965061512960, lo := 1138467, hi := 2276930, k := 6299320806415, N0 := 51431266868309354825747230366708044785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (942521, 1), (1003273, 1), (2255432300625506136523, 1)], hprime := hprime_6461, heq := rfl },
  { C := 3380195, D := 1824768, P := 2121599864519, Q := 1965024472320, lo := 1138582, hi := 2277160, k := 6298565042315, N0 := 51429327972671752131289262600167399285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (114883, 1), (11960651, 1), (1333848311, 1), (89508277861, 1)], hprime := hprime_6462, heq := rfl },
  { C := 3380195, D := 1824768, P := 1816841651533, Q := 1682756275200, lo := 11388247, hi := 22776491, k := 539264718265, N0 := 37715311881993806575408777113336113735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (557, 1), (96822712230617051254882898213, 1)], hprime := hprime_6463, heq := rfl },
  { C := 3380195, D := 1824768, P := 2121399905059, Q := 1964839269120, lo := 1139158, hi := 2278313, k := 6294786221815, N0 := 51419634042698966216198575896971499785, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (151, 1), (1702717, 1), (169249040689959577795673, 1)], hprime := hprime_6464, heq := rfl },
  { C := 3380195, D := 1824768, P := 2121239937491, Q := 1964691106560, lo := 1139619, hi := 2279235, k := 6291763165415, N0 := 51411879556579010552765009089823573785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (117691739549, 1), (18114661924669911986591, 1)], hprime := hprime_6465, heq := rfl },
  { C := 3380195, D := 1824768, P := 2121179949653, Q := 1964635545600, lo := 1139792, hi := 2279582, k := 6290629519265, N0 := 51408971775043214757207188372757616735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (3313, 1), (31414372793, 1), (1204905261899179213, 1)], hprime := hprime_6466, heq := rfl },
  { C := 3380195, D := 1824768, P := 2120979990193, Q := 1964450342400, lo := 1140370, hi := 2280737, k := 6286850698765, N0 := 51399279763823725292313534122837365235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (157, 1), (4583429, 1), (5098042763841140389373, 1)], hprime := hprime_6467, heq := rfl },
  { C := 3380195, D := 1824768, P := 1816801659641, Q := 1682719234560, lo := 11403979, hi := 22807955, k := 538508954165, N0 := 37713651534513325693840006349468825035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (14957, 1), (39311243586361, 1), (139989815267543, 1)], hprime := hprime_6468, heq := rfl },
  { C := 3380195, D := 1824768, P := 190251149663, Q := 176210496000, lo := 1140438, hi := 2280872, k := 563894731715, N0 := 413559946524160590139442086258228285, pe := [(5, 1), (7, 1), (120713, 1), (15499261629001, 1), (6315465595546927, 1)], hprime := hprime_6469, heq := rfl },
  { C := 3380195, D := 1824768, P := 2120880010463, Q := 1964357740800, lo := 1140659, hi := 2281315, k := 6284961288515, N0 := 51394434100848497783116177078819319485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (4241, 1), (15761889757, 1), (80308544957003351, 1)], hprime := hprime_6470, heq := rfl },
  { C := 3380195, D := 1824768, P := 2120800026679, Q := 1964283659520, lo := 1140890, hi := 2281778, k := 6283449760315, N0 := 51390557734932884042918037082457081285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (821573, 1), (3783821, 1), (685518727000781706023, 1)], hprime := hprime_6471, heq := rfl },
  { C := 3380195, D := 1824768, P := 2120740038841, Q := 1964228098560, lo := 1141064, hi := 2282125, k := 6282316114165, N0 := 51387650556433838560279283707849185035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (680597, 1), (5315769863671782377118073, 1)], hprime := hprime_6472, heq := rfl },
  { C := 3380195, D := 1824768, P := 2120560075327, Q := 1964061415680, lo := 1141585, hi := 2283167, k := 6278915175715, N0 := 51378929514330406913842260500582091485, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (51691, 1), (3935563, 1), (107969831, 1), (1065938548723, 1)], hprime := hprime_6473, heq := rfl },
  { C := 3380195, D := 1824768, P := 2120380111813, Q := 1963894732800, lo := 1142107, hi := 2284211, k := 6275514237265, N0 := 51370209212317532469624092668149890735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (14256883, 1), (5152304060208117671905027, 1)], hprime := hprime_6474, heq := rfl },
  { C := 3380195, D := 1824768, P := 1816741671803, Q := 1682663673600, lo := 11427659, hi := 22855316, k := 537375308015, N0 := 37711161081819507816136744219856307985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3665930869, 1), (426577914669528402710431, 1)], hprime := hprime_6475, heq := rfl },
  { C := 3380195, D := 1824768, P := 2120140160461, Q := 1963672488960, lo := 1142803, hi := 2285604, k := 6270979652665, N0 := 51358583294219011080784755030205678535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (10729, 1), (28357535460116982135761561603, 1)], hprime := hprime_6476, heq := rfl },
  { C := 3380195, D := 1824768, P := 2119960196947, Q := 1963505806080, lo := 1143326, hi := 2286650, k := 6267578714215, N0 := 51349864719084103441743916405721560985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2129374444083935452695165515476739, 1)], hprime := hprime_6477, heq := rfl },
  { C := 3380195, D := 1824768, P := 2119860217217, Q := 1963413204480, lo := 1143617, hi := 2287231, k := 6265689303965, N0 := 51345021386023593050642955912109659235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2268779, 1), (6050356303, 1), (22158476042906171, 1)], hprime := hprime_6478, heq := rfl },
  { C := 3380195, D := 1824768, P := 2119540282081, Q := 1963116879360, lo := 1144549, hi := 2289095, k := 6259643191165, N0 := 51329524255232596959277508295172092035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (64627, 1), (20910862805669, 1), (54312028790267, 1)], hprime := hprime_6479, heq := rfl },
  { C := 3380195, D := 1824768, P := 2119360318567, Q := 1962950196480, lo := 1145074, hi := 2290145, k := 6256242252715, N0 := 51320808147066213327632854253470950485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (8649691, 1), (526852137858815689187287, 1)], hprime := hprime_6480, heq := rfl },
  { C := 3380195, D := 1824768, P := 2119260338837, Q := 1962857594880, lo := 1145366, hi := 2290729, k := 6254352842465, N0 := 51315966184543771829529774083627368735, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (8219, 1), (1729457, 1), (500685837181390511117, 1)], hprime := hprime_6481, heq := rfl },
  { C := 3380195, D := 1824768, P := 2119060379377, Q := 1962672391680, lo := 1145950, hi := 2291897, k := 6250574021965, N0 := 51306282944767923279822553905824365235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (719, 1), (2959064251110619016368458963631, 1)], hprime := hprime_6482, heq := rfl },
  { C := 3380195, D := 1824768, P := 2119000391539, Q := 1962616830720, lo := 1146126, hi := 2292248, k := 6249440375815, N0 := 51303378151005117671000112294573345785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (6343842059, 1), (25796630458246417637677, 1)], hprime := hprime_6483, heq := rfl },
  { C := 3380195, D := 1824768, P := 2118900411809, Q := 1962524229120, lo := 1146418, hi := 2292833, k := 6247550965565, N0 := 51298537010805517508695760318990756035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (11166427, 1), (2843339245911611219052001, 1)], hprime := hprime_6484, heq := rfl },
  { C := 3380195, D := 1824768, P := 2118880415863, Q := 1962505708800, lo := 1146477, hi := 2292950, k := 6247173083515, N0 := 51297568810176358854094847530349604485, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (61, 1), (83, 1), (109, 1), (1857355957, 1), (9563573814977593, 1)], hprime := hprime_6485, heq := rfl },
  { C := 3380195, D := 1824768, P := 2118840423971, Q := 1962468668160, lo := 1146594, hi := 2293185, k := 6246417319415, N0 := 51295632436328802922752979559542667785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (4393680839, 1), (8999768989, 1), (2831259349091, 1)], hprime := hprime_6486, heq := rfl },
  { C := 3380195, D := 1824768, P := 190232634637, Q := 176193346560, lo := 1146631, hi := 2293259, k := 560794381945, N0 := 413479454113233947721538823347032455, pe := [(5, 1), (7, 4), (53611, 1), (642447822838103933539189681, 1)], hprime := hprime_6487, heq := rfl },
  { C := 3380195, D := 1824768, P := 2118480496943, Q := 1962135302400, lo := 1147649, hi := 2295294, k := 6239615442515, N0 := 51278206716346482212273624210802221485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (7235185245161, 1), (22607500817302409123, 1)], hprime := hprime_6488, heq := rfl },
  { C := 3380195, D := 1824768, P := 2118460500997, Q := 1962116782080, lo := 1147707, hi := 2295412, k := 6239237560465, N0 := 51277238707592653202692414667488634735, pe := [(5, 1), (7, 3), (13, 1), (17, 1), (19, 1), (41, 1), (53, 1), (6223766417261, 1), (526503933395707, 1)], hprime := hprime_6489, heq := rfl },
  { C := 3380195, D := 1824768, P := 2118360521267, Q := 1962024180480, lo := 1148001, hi := 2295999, k := 6237348150215, N0 := 51272398800877315044086154983297532985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1861, 1), (149861, 1), (5367737, 1), (1420267476880711507, 1)], hprime := hprime_6490, heq := rfl },
  { C := 3380195, D := 1824768, P := 2118340525321, Q := 1962005660160, lo := 1148060, hi := 2296116, k := 6236970268165, N0 := 51271430846945008790224860652934679035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (109, 1), (337, 1), (907, 1), (2774576154122424675042193, 1)], hprime := hprime_6491, heq := rfl },
  { C := 3380195, D := 1824768, P := 2118300533429, Q := 1961968619520, lo := 1148177, hi := 2296351, k := 6236214504065, N0 := 51269494966491157660362229598684337535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (844643161, 1), (10379988433, 1), (242494355264893, 1)], hprime := hprime_6492, heq := rfl },
  { C := 3380195, D := 1824768, P := 2118240545591, Q := 1961913058560, lo := 1148353, hi := 2296704, k := 6235080857915, N0 := 51266591214337284410218177033497241285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10007, 1), (101141, 1), (2100467819490203674194157, 1)], hprime := hprime_6493, heq := rfl },
  { C := 3380195, D := 1824768, P := 2118160561807, Q := 1961838977280, lo := 1148588, hi := 2297174, k := 6233569329715, N0 := 51262719672715673173372575776799489485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (943799, 1), (3888611, 1), (18684379084954117421, 1)], hprime := hprime_6494, heq := rfl },
  { C := 3380195, D := 1824768, P := 2117740646941, Q := 1961450050560, lo := 1149824, hi := 2299646, k := 6225633806665, N0 := 51242396477643834742679459745730852535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (17957, 1), (118333683505162982864390016937, 1)], hprime := hprime_6495, heq := rfl },
  { C := 3380195, D := 1824768, P := 1816561708289, Q := 1682496990720, lo := 11499304, hi := 22998605, k := 533974369565, N0 := 37703690217131758984506194747575352035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11556533, 1), (5944785047, 1), (22757936041388059, 1)], hprime := hprime_6496, heq := rfl },
  { C := 3380195, D := 1824768, P := 2117680659103, Q := 1961394489600, lo := 1150001, hi := 2299999, k := 6224500160515, N0 := 51239493492991280072614220161854015485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (133166519183, 1), (15955944383538433084033, 1)], hprime := hprime_6497, heq := rfl },
  { C := 3380195, D := 1824768, P := 2117580679373, Q := 1961301888000, lo := 1150296, hi := 2300589, k := 6222610750265, N0 := 51234655367975431474905204898561729735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (70573, 1), (51678383, 1), (582544434421993008671, 1)], hprime := hprime_6498, heq := rfl },
  { C := 3380195, D := 1824768, P := 2117460703697, Q := 1961190766080, lo := 1150650, hi := 2301297, k := 6220343457965, N0 := 51228849919474788314113920253840017235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (448424531, 1), (473029873, 1), (10014964378418603, 1)], hprime := hprime_6499, heq := rfl },
  { C := 3380195, D := 1824768, P := 2117380719913, Q := 1961116684800, lo := 1150886, hi := 2301770, k := 6218831929765, N0 := 51224979803212768725986114533861318235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (53995154599783, 1), (39340487797171212383, 1)], hprime := hprime_6500, heq := rfl },
  { C := 3380195, D := 1824768, P := 2117340728021, Q := 1961079644160, lo := 1151005, hi := 2302006, k := 6218076165665, N0 := 51223044799903281687642126886822701535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (9781, 1), (86323, 1), (352637, 1), (1019160121317441377, 1)], hprime := hprime_6501, heq := rfl },
  { C := 3380195, D := 1824768, P := 2117040788831, Q := 1960801839360, lo := 1151892, hi := 2303780, k := 6212407934915, N0 := 51208533440039487459110417809236148285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (1847, 1), (18847699179087969587411485277, 1)], hprime := hprime_6502, heq := rfl },
  { C := 3380195, D := 1824768, P := 2116980800993, Q := 1960746278400, lo := 1152069, hi := 2304135, k := 6211274288765, N0 := 51205631414763581014143694451997135235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (1179223, 1), (9140465044174005600907019, 1)], hprime := hprime_6503, heq := rfl },
  { C := 3380195, D := 1824768, P := 2116840829371, Q := 1960616636160, lo := 1152484, hi := 2304964, k := 6208629114415, N0 := 51198860342245348717587512027318712785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4831, 1), (67871867813, 1), (6475095664769860753, 1)], hprime := hprime_6504, heq := rfl },
  { C := 3380195, D := 1824768, P := 2116800837479, Q := 1960579595520, lo := 1152602, hi := 2305202, k := 6207873350315, N0 := 51196925832329566480722761296836691285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (4129, 1), (15403481, 1), (145766382320235452579, 1)], hprime := hprime_6505, heq := rfl },
  { C := 3380195, D := 1824768, P := 2116680861803, Q := 1960468473600, lo := 1152958, hi := 2305913, k := 6205606058015, N0 := 51191122521868310793008169957193557985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2895048326928143, 1), (733249151077230773, 1)], hprime := hprime_6506, heq := rfl },
  { C := 3380195, D := 1824768, P := 2116500898289, Q := 1960301790720, lo := 1153492, hi := 2306981, k := 6202205119565, N0 := 51182418172918558263285329093424602035, pe := [(5, 1), (7, 4), (13, 1), (23, 1), (53, 1), (227, 1), (23497, 1), (10960583, 1), (4601926195028453, 1)], hprime := hprime_6507, heq := rfl },
  { C := 3380195, D := 1824768, P := 2116480902343, Q := 1960283270400, lo := 1153552, hi := 2307100, k := 6201827237515, N0 := 51181451068719854723082720563798106485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61238173, 1), (34657968528181326354259043, 1)], hprime := hprime_6508, heq := rfl },
  { C := 3380195, D := 1824768, P := 2116380922613, Q := 1960190668800, lo := 1153849, hi := 2307694, k := 6199937827265, N0 := 51176615684780143911369465948042460735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (22340041, 1), (214029294599, 1), (443840685693371, 1)], hprime := hprime_6509, heq := rfl },
  { C := 3380195, D := 1824768, P := 2116200959099, Q := 1960023985920, lo := 1154384, hi := 2308764, k := 6196536888815, N0 := 51167912569314653385344717375664992785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2121829258524348056618068313318059, 1)], hprime := hprime_6510, heq := rfl },
  { C := 3380195, D := 1824768, P := 2116180963153, Q := 1960005465600, lo := 1154443, hi := 2308883, k := 6196159006765, N0 := 51166945602169756734441896878415329235, pe := [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (23525141, 1), (41792625871, 1), (5978099376859, 1)], hprime := hprime_6511, heq := rfl },
  { C := 3380195, D := 1824768, P := 2116140971261, Q := 1959968424960, lo := 1154562, hi := 2309121, k := 6195403242665, N0 := 51165011695290724810496213490391368535, pe := [(5, 1), (7, 1), (13, 3), (53, 1), (336866711, 1), (6451158689, 1), (5777012210659, 1)], hprime := hprime_6512, heq := rfl },
  { C := 3380195, D := 1824768, P := 2116000999639, Q := 1959838782720, lo := 1154979, hi := 2309955, k := 6192758068315, N0 := 51158243309027107544215876500298853285, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (83, 1), (113, 1), (5516809202623232083780342981, 1)], hprime := hprime_6513, heq := rfl },
  { C := 3380195, D := 1824768, P := 2115961007747, Q := 1959801742080, lo := 1155098, hi := 2310193, k := 6192002304215, N0 := 51156309566612643887429938751127090985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1258217, 1), (1685995424956781320225204667, 1)], hprime := hprime_6514, heq := rfl },
  { C := 3380195, D := 1824768, P := 2115761048287, Q := 1959616538880, lo := 1155694, hi := 2311385, k := 6188223483715, N0 := 51146641402755553160699402134775607485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (641, 1), (2203, 1), (444979, 1), (3375342221603493038767, 1)], hprime := hprime_6515, heq := rfl },
  { C := 3380195, D := 1824768, P := 2115541092881, Q := 1959412815360, lo := 1156351, hi := 2312699, k := 6184066781165, N0 := 51136007477827066408904179706090582035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (14931685189, 1), (2119609820039968030543, 1)], hprime := hprime_6516, heq := rfl },
  { C := 3380195, D := 1824768, P := 2115401121259, Q := 1959283173120, lo := 1156769, hi := 2313535, k := 6181421606815, N0 := 51129241010316745592820875169273714785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (479, 1), (39023, 1), (41593, 1), (160419347239917850867, 1)], hprime := hprime_6517, heq := rfl },
  { C := 3380195, D := 1824768, P := 2115301141529, Q := 1959190571520, lo := 1157068, hi := 2314133, k := 6179532196565, N0 := 51124408093345558788503805136301045035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (281, 1), (367, 1), (3907, 1), (35313353576007137991169, 1)], hprime := hprime_6518, heq := rfl },
  { C := 3380195, D := 1824768, P := 2115281145583, Q := 1959172051200, lo := 1157128, hi := 2314253, k := 6179154314515, N0 := 51123441537362082805500348736181877485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (1613, 1), (2029, 1), (91257203, 1), (20338729518294881, 1)], hprime := hprime_6519, heq := rfl },
  { C := 3380195, D := 1824768, P := 2115161169907, Q := 1959060929280, lo := 1157487, hi := 2314971, k := 6176887022215, N0 := 51117642393336556552499313580794436985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (15731, 1), (149888228359897405736295131, 1)], hprime := hprime_6520, heq := rfl },
  { C := 3380195, D := 1824768, P := 2115001202339, Q := 1958912766720, lo := 1157966, hi := 2315929, k := 6173863965815, N0 := 51109910712970067268550475361151355785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (539653612621, 1), (3927378581279334133279, 1)], hprime := hprime_6521, heq := rfl },
  { C := 3380195, D := 1824768, P := 2114641275311, Q := 1958579400960, lo := 1159046, hi := 2318089, k := 6167062088915, N0 := 51092516570184853852742282672033002285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (17977, 1), (823219, 1), (143165186821528226695693, 1)], hprime := hprime_6522, heq := rfl },
  { C := 3380195, D := 1824768, P := 2114581287473, Q := 1958523840000, lo := 1159226, hi := 2318450, k := 6165928442765, N0 := 51089617834200312750970472091837957235, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (60083, 1), (18946427, 1), (4936567815261911177, 1)], hprime := hprime_6523, heq := rfl },
  { C := 3380195, D := 1824768, P := 2114561291527, Q := 1958505319680, lo := 1159286, hi := 2318570, k := 6165550560715, N0 := 51088651607145973302286506969423186485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (379295149, 1), (5585472087438444291436211, 1)], hprime := hprime_6524, heq := rfl },
  { C := 3380195, D := 1824768, P := 2114501303689, Q := 1958449758720, lo := 1159467, hi := 2318930, k := 6164416914565, N0 := 51085752980804477711954526815129607035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (13886597, 1), (152551576711107892763931397, 1)], hprime := hprime_6525, heq := rfl },
  { C := 3380195, D := 1824768, P := 1816321756937, Q := 1682274746880, lo := 11596262, hi := 23192521, k := 529439784965, N0 := 37693730215466738412450348256499466235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (1211606704378351, 1), (3696534440221411, 1)], hprime := hprime_6526, heq := rfl },
  { C := 3380195, D := 1824768, P := 2114261352337, Q := 1958227514880, lo := 1160189, hi := 2320374, k := 6159882329965, N0 := 51074159297761336686425334392216281235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (41539, 1), (3451031, 1), (77571779, 1), (27208667360057, 1)], hprime := hprime_6527, heq := rfl },
  { C := 3380195, D := 1824768, P := 1791066877139, Q := 1658883582720, lo := 116036104, hi := 232072205, k := 52174755815, N0 := 36652796745942623592944612978162165785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (39797575337929, 1), (5455884888258912253, 1)], hprime := hprime_6528, heq := rfl },
  { C := 3380195, D := 1824768, P := 1816301760991, Q := 1682256226560, lo := 11604417, hi := 23208831, k := 529061902915, N0 := 37692900274717969683475602529606436285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1563047906892721114803052147194959, 1)], hprime := hprime_6529, heq := rfl },
  { C := 3380195, D := 1824768, P := 2114141376661, Q := 1958116392960, lo := 1160550, hi := 2321097, k := 6157615037665, N0 := 51068362949633470975139975097316213535, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (193, 1), (11532896597, 1), (17951183784123155693, 1)], hprime := hprime_6530, heq := rfl },
  { C := 3380195, D := 1824768, P := 2113981409093, Q := 1957968230400, lo := 1161032, hi := 2322061, k := 6154591981265, N0 := 51060634997130529080145371358322962735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (1002191, 1), (86963593, 1), (31840980596213081, 1)], hprime := hprime_6531, heq := rfl },
  { C := 3380195, D := 1824768, P := 2113901425309, Q := 1957894149120, lo := 1161273, hi := 2322544, k := 6153080453065, N0 := 51056771240165149155527730340629268535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (83, 1), (107, 1), (12547309475974116231199526831, 1)], hprime := hprime_6532, heq := rfl },
  { C := 3380195, D := 1824768, P := 2113841437471, Q := 1957838588160, lo := 1161454, hi := 2322906, k := 6151946806915, N0 := 51053873518378779034574351200022780285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (14067281, 1), (21499741045885053184598377, 1)], hprime := hprime_6533, heq := rfl },
  { C := 3380195, D := 1824768, P := 2113601486119, Q := 1957616344320, lo := 1162179, hi := 2324355, k := 6147412222315, N0 := 51042283453556139886559562831857819285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (499, 1), (1019, 1), (6101, 1), (2654813092556989448827, 1)], hprime := hprime_6534, heq := rfl },
  { C := 3380195, D := 1824768, P := 2113301546929, Q := 1957338539520, lo := 1163087, hi := 2326170, k := 6141743991565, N0 := 51027797722754233957088215808738850035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (181439, 1), (2450156759, 1), (153544176858711239, 1)], hprime := hprime_6535, heq := rfl },
  { C := 3380195, D := 1824768, P := 2113261555037, Q := 1957301498880, lo := 1163208, hi := 2326413, k := 6140988227465, N0 := 51025866447308294307698462642350063735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (46091, 1), (45907853914366940169243357479, 1)], hprime := hprime_6536, heq := rfl },
  { C := 3380195, D := 1824768, P := 2113061595577, Q := 1957116295680, lo := 1163814, hi := 2327625, k := 6137209406965, N0 := 51016210618293823617948848939913460235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (719, 1), (1416137, 1), (632655914983, 1), (3284121360761, 1)], hprime := hprime_6537, heq := rfl },
  { C := 3380195, D := 1824768, P := 2112961615847, Q := 1957023694080, lo := 1164117, hi := 2328231, k := 6135319996715, N0 := 51011383046421105496323512169637238485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (9318670914500380518152924024957, 1)], hprime := hprime_6538, heq := rfl },
  { C := 3380195, D := 1824768, P := 2112901628009, Q := 1956968133120, lo := 1164299, hi := 2328596, k := 6134186350565, N0 := 51008486612940520134788140533372971035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (7767899, 1), (1425667452279269584580101, 1)], hprime := hprime_6539, heq := rfl },
  { C := 3380195, D := 1824768, P := 2112761656387, Q := 1956838490880, lo := 1164724, hi := 2329446, k := 6131541176215, N0 := 51001728587944703699571778790968954985, pe := [(5, 1), (7, 1), (13, 3), (19, 1), (53, 1), (4423, 1), (8670583, 1), (47636621, 1), (360538075741, 1)], hprime := hprime_6540, heq := rfl },
  { C := 3380195, D := 1824768, P := 2112701668549, Q := 1956782929920, lo := 1164907, hi := 2329810, k := 6130407530065, N0 := 50998832428571732116635983219458351535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (433051, 1), (115439399, 1), (111619649472081979, 1)], hprime := hprime_6541, heq := rfl },
  { C := 3380195, D := 1824768, P := 2112541700981, Q := 1956634767360, lo := 1165393, hi := 2330783, k := 6127384473665, N0 := 50991109738934974770753239923735449535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (941, 1), (4080163, 1), (32917888859, 1), (187982785073, 1)], hprime := hprime_6542, heq := rfl },
  { C := 3380195, D := 1824768, P := 2112481713143, Q := 1956579206400, lo := 1165576, hi := 2331148, k := 6126250827515, N0 := 50988213881080378344276978023453876485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131771, 1), (259165019, 1), (61913635910177263711, 1)], hprime := hprime_6543, heq := rfl },
  { C := 3380195, D := 1824768, P := 190177089559, Q := 176141898240, lo := 1165629, hi := 2331254, k := 551493332635, N0 := 413238023884465364768615663932510565, pe := [(5, 1), (7, 1), (4192283, 1), (2372215277, 1), (1187209986954891049, 1)], hprime := hprime_6544, heq := rfl },
  { C := 3380195, D := 1824768, P := 2112401729359, Q := 1956505125120, lo := 1165819, hi := 2331635, k := 6124739299315, N0 := 50984352865191136205655097653296822285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1949, 1), (62483, 1), (17361047795193984319950377, 1)], hprime := hprime_6545, heq := rfl },
  { C := 3380195, D := 1824768, P := 2112281753683, Q := 1956394003200, lo := 1166185, hi := 2332366, k := 6122472007015, N0 := 50978561615464886776321853162814904985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2113977259608745045669577157902339, 1)], hprime := hprime_6546, heq := rfl },
  { C := 3380195, D := 1824768, P := 76253149351, Q := 70625617920, lo := 1166553, hi := 2333103, k := 220950781675, N0 := 66435384505336480310013064836456725, pe := [(5, 2), (13, 2), (23, 1), (58883480693, 1), (11610513551250295559, 1)], hprime := hprime_6547, heq := rfl },
  { C := 3380195, D := 1824768, P := 2112041802331, Q := 1956171759360, lo := 1166917, hi := 2333830, k := 6117937422415, N0 := 50966980102799797520613838014964260785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12647, 1), (69149, 1), (7358006401, 1), (328449081317153, 1)], hprime := hprime_6548, heq := rfl },
  { C := 3380195, D := 1824768, P := 2111981814493, Q := 1956116198400, lo := 1167100, hi := 2334196, k := 6116803776265, N0 := 50964084930214235540636516276566847735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (1933, 1), (18440816599, 1), (4560596079205492259, 1)], hprime := hprime_6549, heq := rfl },
  { C := 3380195, D := 1824768, P := 2111881834763, Q := 1956023596800, lo := 1167405, hi := 2334807, k := 6114914366015, N0 := 50959259825310041426407364089073601985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (151391, 1), (1994057821545286066733602547, 1)], hprime := hprime_6550, heq := rfl },
  { C := 3380195, D := 1824768, P := 2111861838817, Q := 1956005076480, lo := 1167466, hi := 2334929, k := 6114536483965, N0 := 50958294831739963981421491258050319235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2113136837310386231864876270290289, 1)], hprime := hprime_6551, heq := rfl },
  { C := 3380195, D := 1824768, P := 2111761859087, Q := 1955912474880, lo := 1167772, hi := 2335540, k := 6112647073715, N0 := 50953470000943383645791915135310737485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (131, 1), (6607, 1), (12781, 1), (237911, 1), (7503221403297491, 1)], hprime := hprime_6552, heq := rfl },
  { C := 3380195, D := 1824768, P := 2111741863141, Q := 1955893954560, lo := 1167833, hi := 2335663, k := 6112269191665, N0 := 50952505062194828956525957517238187535, pe := [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (2053, 1), (624251, 1), (19441957, 1), (281723843397379, 1)], hprime := hprime_6553, heq := rfl },
  { C := 3380195, D := 1824768, P := 2111701871249, Q := 1955856913920, lo := 1167955, hi := 2335907, k := 6111513427565, N0 := 50950575212108480955853999887568454035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (367, 1), (54713, 1), (263293, 1), (399637210997477198003, 1)], hprime := hprime_6554, heq := rfl },
  { C := 3380195, D := 1824768, P := 2111561899627, Q := 1955727271680, lo := 1168383, hi := 2336764, k := 6108868253215, N0 := 50943821024619257421031703051715733985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (157, 1), (491, 1), (9916605542087, 1), (45303341051471, 1)], hprime := hprime_6555, heq := rfl },
  { C := 3380195, D := 1824768, P := 2111501911789, Q := 1955671710720, lo := 1168567, hi := 2337131, k := 6107734607065, N0 := 50940926509891968509693363868727114535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (322057, 1), (6559138936059707812850777237, 1)], hprime := hprime_6556, heq := rfl },
  { C := 3380195, D := 1824768, P := 2111441923951, Q := 1955616149760, lo := 1168751, hi := 2337499, k := 6106600960915, N0 := 50938032077396963731934897505164594285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (881017, 1), (3362645443827977147667679, 1)], hprime := hprime_6557, heq := rfl },
  { C := 3380195, D := 1824768, P := 2111341944221, Q := 1955523548160, lo := 1169057, hi := 2338111, k := 6104711550665, N0 := 50933208205977031621403837609062836535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (15607983741631, 1), (4365211277248174669, 1)], hprime := hprime_6558, heq := rfl },
  { C := 3380195, D := 1824768, P := 2111101992869, Q := 1955301304320, lo := 1169793, hi := 2339583, k := 6100176966065, N0 := 50921631846535081403367852478581075535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (971, 1), (1187, 1), (1681619, 1), (37568122732203297667, 1)], hprime := hprime_6559, heq := rfl },
  { C := 3380195, D := 1824768, P := 2111081996923, Q := 1955282784000, lo := 1169855, hi := 2339706, k := 6099799084015, N0 := 50920667209304901870561428531737555985, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (3771230623, 1), (13656514520845519985773, 1)], hprime := hprime_6560, heq := rfl },
  { C := 3380195, D := 1824768, P := 2110862041517, Q := 1955079060480, lo := 1170530, hi := 2341058, k := 6095642381465, N0 := 50910056802809677322609832458916901735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (67, 2), (219491, 1), (112770730018887474671069, 1)], hprime := hprime_6561, heq := rfl },
  { C := 3380195, D := 1824768, P := 2110542106381, Q := 1954782735360, lo := 1171515, hi := 2343027, k := 6089596268665, N0 := 50894625457845988095142640382858694535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5689, 1), (19081, 1), (1327111, 1), (14650091669249687291, 1)], hprime := hprime_6562, heq := rfl },
  { C := 3380195, D := 1824768, P := 2110502114489, Q := 1954745694720, lo := 1171638, hi := 2343273, k := 6088840504565, N0 := 50892696704190095208868987012203617035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2549, 1), (846730403, 1), (977807149018522920247, 1)], hprime := hprime_6563, heq := rfl },
  { C := 3380195, D := 1824768, P := 1816021817747, Q := 1681996942080, lo := 11719821, hi := 23439638, k := 523771554215, N0 := 37681282063611855702927678579741840985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (35053, 1), (44577243696962751216387866863, 1)], hprime := hprime_6564, heq := rfl },
  { C := 3380195, D := 1824768, P := 2110302155029, Q := 1954560491520, lo := 1172255, hi := 2344506, k := 6085061684065, N0 := 50883053484125858334699872288435557535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2591, 1), (47903755798715261590896313547, 1)], hprime := hprime_6565, heq := rfl },
  { C := 3380195, D := 1824768, P := 2110242167191, Q := 1954504930560, lo := 1172440, hi := 2344877, k := 6083928037915, N0 := 50880160696276536228538862313395021285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (257, 1), (311, 1), (115274225593181344641582173, 1)], hprime := hprime_6566, heq := rfl },
  { C := 3380195, D := 1824768, P := 2110202175299, Q := 1954467889920, lo := 1172563, hi := 2345123, k := 6083172273815, N0 := 50878232216728257120864785007493607785, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (379, 1), (25653451400283409958428839313, 1)], hprime := hprime_6567, heq := rfl },
  { C := 3380195, D := 1824768, P := 2110182179353, Q := 1954449369600, lo := 1172625, hi := 2345247, k := 6082794391765, N0 := 50877267990659498255957725157780584235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (797, 1), (587124409, 1), (67293521561915524279, 1)], hprime := hprime_6568, heq := rfl },
  { C := 3380195, D := 1824768, P := 2110082199623, Q := 1954356768000, lo := 1172934, hi := 2345864, k := 6080904981515, N0 := 50872446997369510820722213941592298485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (806521, 1), (2615650308217466182466784559, 1)], hprime := hprime_6569, heq := rfl },
  { C := 3380195, D := 1824768, P := 2110062203677, Q := 1954338247680, lo := 1172995, hi := 2345988, k := 6080527099465, N0 := 50871482826122274711535069304830007735, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (821, 1), (5009, 1), (8269, 1), (400370941, 1), (962390938129, 1)], hprime := hprime_6570, heq := rfl },
  { C := 3380195, D := 1824768, P := 2109962223947, Q := 1954245646080, lo := 1173304, hi := 2346606, k := 6078637689215, N0 := 50866662106939901054899134153395385985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (219071, 1), (487247, 1), (1162419770385382228091, 1)], hprime := hprime_6571, heq := rfl },
  { C := 3380195, D := 1824768, P := 2109642288811, Q := 1953949320960, lo := 1174295, hi := 2348586, k := 6072591576415, N0 := 50851237340558942513821767631425114785, pe := [(5, 1), (7, 4), (13, 2), (53, 1), (472908136556727043031517259601, 1)], hprime := hprime_6572, heq := rfl },
  { C := 3380195, D := 1824768, P := 2109242369891, Q := 1953578914560, lo := 1175535, hi := 2351067, k := 6065033935415, N0 := 50831959671874109680669972256006243785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3181657, 1), (4719972603127, 1), (140364327855181, 1)], hprime := hprime_6573, heq := rfl },
  { C := 3380195, D := 1824768, P := 2109182382053, Q := 1953523353600, lo := 1175721, hi := 2351440, k := 6063900289265, N0 := 50829068336795140601086715424160126735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2221, 1), (47849138563, 1), (19833629726464438243, 1)], hprime := hprime_6574, heq := rfl },
  { C := 3380195, D := 1824768, P := 2109002418539, Q := 1953356670720, lo := 1176281, hi := 2352558, k := 6060499350815, N0 := 50820394824951938163816181845178370785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (16087163393267292114539011335689, 1)], hprime := hprime_6575, heq := rfl },
  { C := 3380195, D := 1824768, P := 2108862446917, Q := 1953227028480, lo := 1176716, hi := 2353429, k := 6057854176465, N0 := 50813649271852548654880531049066066735, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (1013, 1), (31467983, 1), (35734093, 1), (4590150842729, 1)], hprime := hprime_6576, heq := rfl },
  { C := 3380195, D := 1824768, P := 2108802459079, Q := 1953171467520, lo := 1176903, hi := 2353803, k := 6056720530315, N0 := 50810758457578045754636468740251911285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (9173, 1), (48989, 1), (471259, 1), (3059527, 1), (464564966597, 1)], hprime := hprime_6577, heq := rfl },
  { C := 3380195, D := 1824768, P := 2108702479349, Q := 1953078865920, lo := 1177214, hi := 2354426, k := 6054831120065, N0 := 50805940616525616773296082268730761535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10663, 1), (189052010699, 1), (1045120869537123257, 1)], hprime := hprime_6578, heq := rfl },
  { C := 3380195, D := 1824768, P := 2108682483403, Q := 1953060345600, lo := 1177277, hi := 2354551, k := 6054453238015, N0 := 50804977075725892354887962580901897985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (12583, 1), (429589, 1), (93105091, 1), (182003768157829, 1)], hprime := hprime_6579, heq := rfl },
  { C := 3380195, D := 1824768, P := 2108642491511, Q := 1953023304960, lo := 1177401, hi := 2354800, k := 6053697473915, N0 := 50803050021537204895931680811719537285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (32229499, 1), (65365556901762610606747141, 1)], hprime := hprime_6580, heq := rfl },
  { C := 3380195, D := 1824768, P := 2108582503673, Q := 1952967744000, lo := 1177588, hi := 2355174, k := 6052563827765, N0 := 50800159508781077152147152174134412235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (9907, 1), (1071491411, 1), (10444637019345541403, 1)], hprime := hprime_6581, heq := rfl },
  { C := 3380195, D := 1824768, P := 2108262568537, Q := 1952671418880, lo := 1178587, hi := 2357171, k := 6046517714965, N0 := 50784744829560305663534184835098976235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (22123, 1), (54670849493041, 1), (102422941804219, 1)], hprime := hprime_6582, heq := rfl },
  { C := 3380195, D := 1824768, P := 2108142592861, Q := 1952560296960, lo := 1178962, hi := 2357921, k := 6044250422665, N0 := 50778964927889266668223389425418748535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1297, 1), (2292887, 1), (708066340441547985199531, 1)], hprime := hprime_6583, heq := rfl },
  { C := 3380195, D := 1824768, P := 2108102600969, Q := 1952523256320, lo := 1179087, hi := 2358171, k := 6043494658565, N0 := 50777038367094284010746344572792983035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2207184163, 1), (6167137727, 1), (22098349682987, 1)], hprime := hprime_6584, heq := rfl },
  { C := 3380195, D := 1824768, P := 2107962629347, Q := 1952393614080, lo := 1179525, hi := 2359047, k := 6040849484215, N0 := 50770295692124839177106242456594150985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (367, 1), (14918061975283, 1), (54934593501893657, 1)], hprime := hprime_6585, heq := rfl },
  { C := 3380195, D := 1824768, P := 2107842653671, Q := 1952282492160, lo := 1179901, hi := 2359799, k := 6038582191915, N0 := 50764516612776641517594175241174915285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (983, 1), (2141506865427871641568036476673, 1)], hprime := hprime_6586, heq := rfl },
  { C := 3380195, D := 1824768, P := 2107802661779, Q := 1952245451520, lo := 1180026, hi := 2360049, k := 6037826427815, N0 := 50762590326089272638716706453302813785, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (161432359807, 1), (318040228637780973557, 1)], hprime := hprime_6587, heq := rfl },
  { C := 3380195, D := 1824768, P := 1815821858287, Q := 1681811738880, lo := 11803689, hi := 23607376, k := 519992733715, N0 := 37672984437823657974077465731710357485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (18598335157687, 1), (83997950590749964697, 1)], hprime := hprime_6588, heq := rfl },
  { C := 3380195, D := 1824768, P := 2107682686103, Q := 1952134329600, lo := 1180402, hi := 2360801, k := 6035559135515, N0 := 50756811685313257024963960941489440485, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (557, 1), (14753, 1), (5227276223171808256486291, 1)], hprime := hprime_6589, heq := rfl },
  { C := 3380195, D := 1824768, P := 2107662690157, Q := 1952115809280, lo := 1180465, hi := 2360927, k := 6035181253465, N0 := 50755848610496476030175120563741805735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (91688929, 1), (73811076304537094981131, 1)], hprime := hprime_6590, heq := rfl },
  { C := 3380195, D := 1824768, P := 2107602702319, Q := 1952060248320, lo := 1180653, hi := 2361303, k := 6034047607315, N0 := 50752959440867655801528514643449634285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1493, 1), (5113, 1), (715973, 1), (4200379847, 1), (91675501321, 1)], hprime := hprime_6591, heq := rfl },
  { C := 3380195, D := 1824768, P := 2107302763129, Q := 1951782443520, lo := 1181595, hi := 2363187, k := 6028379376565, N0 := 50738514826207816661993577333380265035, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (13127, 1), (283901357, 1), (1888192823083510369, 1)], hprime := hprime_6592, heq := rfl },
  { C := 3380195, D := 1824768, P := 14182178513, Q := 13135524480, lo := 1181630, hi := 2363256, k := 40569891245, N0 := 2298104497837196111027081232553555, pe := [(5, 1), (13, 1), (23, 1), (18443, 1), (262331, 1), (317722081472990964733, 1)], hprime := hprime_6593, heq := rfl },
  { C := 3380195, D := 1824768, P := 2107182787453, Q := 1951671321600, lo := 1181972, hi := 2363942, k := 6026112084265, N0 := 50732737555969869941238712145335211735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1687783, 1), (1246477441631146394127408683, 1)], hprime := hprime_6594, heq := rfl },
  { C := 3380195, D := 1824768, P := 2106962832047, Q := 1951467598080, lo := 1182665, hi := 2365326, k := 6021955381715, N0 := 50722146748169030563156804702401533485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (467, 1), (1195788037, 1), (33331958435642176657, 1)], hprime := hprime_6595, heq := rfl },
  { C := 3380195, D := 1824768, P := 2106882848263, Q := 1951393516800, lo := 1182917, hi := 2365831, k := 6020443853515, N0 := 50718295819439975476999323515179314485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2103184566429192431142414410747639, 1)], hprime := hprime_6596, heq := rfl },
  { C := 3380195, D := 1824768, P := 2106762872587, Q := 1951282394880, lo := 1183295, hi := 2366587, k := 6018176561215, N0 := 50712519700454006626362677799099649985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (93871, 1), (22402499627398151479356435509, 1)], hprime := hprime_6597, heq := rfl },
  { C := 3380195, D := 1824768, P := 2106702884749, Q := 1951226833920, lo := 1183484, hi := 2366966, k := 6017042915065, N0 := 50709631764309448401414164170198966535, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (2062199, 1), (107039174681, 1), (194416798311539, 1)], hprime := hprime_6598, heq := rfl },
  { C := 3380195, D := 1824768, P := 2106662892857, Q := 1951189793280, lo := 1183610, hi := 2367218, k := 6016287150965, N0 := 50707706519231011881215084428390788235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (72275747, 1), (29093375537000023761274787, 1)], hprime := hprime_6599, heq := rfl },
  { C := 3380195, D := 1824768, P := 1815721878557, Q := 1681719137280, lo := 11846083, hi := 23692162, k := 518103323465, N0 := 37668835967564076332901829388636695735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (2466449, 1), (27535626231705012548355307, 1)], hprime := hprime_6600, heq := rfl },
  { C := 3380195, D := 1824768, P := 2106282969883, Q := 1950837907200, lo := 1184811, hi := 2369619, k := 6009107392015, N0 := 50689418513801496567011007711824959985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (78627827, 1), (3819053387333055133435951, 1)], hprime := hprime_6601, heq := rfl },
  { C := 3380195, D := 1824768, P := 2106162994207, Q := 1950726785280, lo := 1185191, hi := 2370378, k := 6006840099715, N0 := 50683644039461210387971818384267279485, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (67, 1), (268880069819, 1), (2845530822571390823, 1)], hprime := hprime_6602, heq := rfl },
  { C := 3380195, D := 1824768, P := 1815701882611, Q := 1681700616960, lo := 11854598, hi := 23709194, k := 517725441415, N0 := 37668006300922921382526659726497329785, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (2789, 1), (6397, 1), (165463, 1), (10798502393800791829, 1)], hprime := hprime_6603, heq := rfl },
  { C := 3380195, D := 1824768, P := 2106003026639, Q := 1950578622720, lo := 1185697, hi := 2371392, k := 6003817043315, N0 := 50675945252008374535972107935063878285, pe := [(5, 1), (7, 2), (13, 3), (53, 1), (1776355346186826841305533131873, 1)], hprime := hprime_6604, heq := rfl },
  { C := 3380195, D := 1824768, P := 2105883050963, Q := 1950467500800, lo := 1186078, hi := 2372152, k := 6001549751015, N0 := 50670171545169406937011731588816456985, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (29, 1), (53, 1), (1543, 1), (153203419, 1), (1060559123112796907, 1)], hprime := hprime_6605, heq := rfl },
  { C := 3380195, D := 1824768, P := 2105763075287, Q := 1950356378880, lo := 1186458, hi := 2372914, k := 5999282458715, N0 := 50664398167259575872370846520273432485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (3253, 1), (55065028937, 1), (378350221851138029, 1)], hprime := hprime_6606, heq := rfl },
  { C := 3380195, D := 1824768, P := 2105583111773, Q := 1950189696000, lo := 1187030, hi := 2374057, k := 5995881520265, N0 := 50655738717136960277258565063154639735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (197, 1), (751, 1), (307073267, 1), (6605339953288048123, 1)], hprime := hprime_6607, heq := rfl },
  { C := 3380195, D := 1824768, P := 2105563115827, Q := 1950171175680, lo := 1187093, hi := 2374184, k := 5995503638215, N0 := 50654776601696827507568240912044828985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1877, 1), (42083, 1), (45689977309, 1), (582024452546081, 1)], hprime := hprime_6608, heq := rfl },
  { C := 3380195, D := 1824768, P := 1815661890719, Q := 1681663576320, lo := 11871667, hi := 23743332, k := 516969677315, N0 := 37666346995051372859636278008693964285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (353, 1), (628699, 1), (1431161, 1), (2441599, 1), (3419563207, 1)], hprime := hprime_6609, heq := rfl },
  { C := 3380195, D := 1824768, P := 2105143200961, Q := 1949782248960, lo := 1188430, hi := 2376856, k := 5987568115165, N0 := 50634574288082665439288169437342016035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (67732671123022968490082025559439, 1)], hprime := hprime_6610, heq := rfl },
  { C := 3380195, D := 1824768, P := 2104903249609, Q := 1949560005120, lo := 1189195, hi := 2378387, k := 5983033530565, N0 := 50623031917984823767599616336314591035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (22458795749623, 1), (93470468746669854383, 1)], hprime := hprime_6611, heq := rfl },
  { C := 3380195, D := 1824768, P := 2104843261771, Q := 1949504444160, lo := 1189386, hi := 2378770, k := 5981899884415, N0 := 50620146531041073683627160109622982785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (331, 1), (38069, 1), (521645653519, 1), (5235175448959, 1)], hprime := hprime_6612, heq := rfl },
  { C := 3380195, D := 1824768, P := 2104803269879, Q := 1949467403520, lo := 1189514, hi := 2379025, k := 5981144120315, N0 := 50618222985429842590745451969287521285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (295513, 1), (993557, 1), (17062247096192985121, 1)], hprime := hprime_6613, heq := rfl },
  { C := 3380195, D := 1824768, P := 2104563318527, Q := 1949245159680, lo := 1190281, hi := 2380559, k := 5976609535715, N0 := 50606682479263774613534016108585011485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (14639, 1), (1080653479, 1), (132654728495408920919, 1)], hprime := hprime_6614, heq := rfl },
  { C := 3380195, D := 1824768, P := 2104483334743, Q := 1949171078400, lo := 1190537, hi := 2381070, k := 5975098007515, N0 := 50602835936256539984969751957421416485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151051, 1), (537169, 1), (25861460290815254575781, 1)], hprime := hprime_6615, heq := rfl },
  { C := 3380195, D := 1824768, P := 2104443342851, Q := 1949134037760, lo := 1190665, hi := 2381326, k := 5974342243415, N0 := 50600912719574445426407535094790351785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (907, 1), (4703, 1), (34757, 1), (3625813, 1), (300260207591563, 1)], hprime := hprime_6616, heq := rfl },
  { C := 3380195, D := 1824768, P := 2104383355013, Q := 1949078476800, lo := 1190857, hi := 2381710, k := 5973208597265, N0 := 50598027963078207033214103817032170735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (157, 1), (3571, 1), (680879, 1), (5001265933, 1), (13241245627, 1)], hprime := hprime_6617, heq := rfl },
  { C := 3380195, D := 1824768, P := 2104243383391, Q := 1948948834560, lo := 1191305, hi := 2382607, k := 5970563422915, N0 := 50591297184379200190795602911142356285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (10987, 1), (26171, 1), (119607736531654690754947, 1)], hprime := hprime_6618, heq := rfl },
  { C := 3380195, D := 1824768, P := 2104183395553, Q := 1948893273600, lo := 1191497, hi := 2382991, k := 5969429776765, N0 := 50588412701990575576201747698137839235, pe := [(5, 1), (7, 2), (13, 2), (17, 1), (53, 1), (85223, 1), (15911702670309937683611669, 1)], hprime := hprime_6619, heq := rfl },
  { C := 3380195, D := 1824768, P := 2103943444201, Q := 1948671029760, lo := 1192267, hi := 2384531, k := 5964895192165, N0 := 50576875594758918453625055040380763035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (14639, 1), (1726136864441933697878510957, 1)], hprime := hprime_6620, heq := rfl },
  { C := 3380195, D := 1824768, P := 2103783476633, Q := 1948522867200, lo := 1192781, hi := 2385559, k := 5961872135765, N0 := 50569184920891450448172796107885816235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1075013, 1), (10958369, 1), (178007807462181310837, 1)], hprime := hprime_6621, heq := rfl },
  { C := 3380195, D := 1824768, P := 2103643505011, Q := 1948393224960, lo := 1193231, hi := 2386459, k := 5959226961415, N0 := 50562456060945740055951327655271649785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (89, 1), (409589, 1), (1644979291, 1), (1840299754454351, 1)], hprime := hprime_6622, heq := rfl },
  { C := 3380195, D := 1824768, P := 2103603513119, Q := 1948356184320, lo := 1193360, hi := 2386716, k := 5958471197315, N0 := 50560533611764964077467923773950844285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11967617, 1), (5008703568433, 1), (34977709869119, 1)], hprime := hprime_6623, heq := rfl },
  { C := 3380195, D := 1824768, P := 2103583517173, Q := 1948337664000, lo := 1193424, hi := 2386845, k := 5958093315265, N0 := 50559572400879956777156200636528124735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (47362433, 1), (44267207073283886853892933, 1)], hprime := hprime_6624, heq := rfl },
  { C := 3380195, D := 1824768, P := 2103483537443, Q := 1948245062400, lo := 1193746, hi := 2387489, k := 5956203905015, N0 := 50554766483508727164897372981791358985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (89, 1), (50224080340370454910121328479, 1)], hprime := hprime_6625, heq := rfl },
  { C := 3380195, D := 1824768, P := 2103183598253, Q := 1947967257600, lo := 1194713, hi := 2389422, k := 5950535674265, N0 := 50540350101933107221118770341349381735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (47797966738909, 1), (43847168874662332321, 1)], hprime := hprime_6626, heq := rfl },
  { C := 3380195, D := 1824768, P := 2103163602307, Q := 1947948737280, lo := 1194777, hi := 2389551, k := 5950157792215, N0 := 50539389082923429565826750449254226985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23, 2), (53, 1), (281, 1), (37871, 1), (28786687, 1), (760734915588379, 1)], hprime := hprime_6627, heq := rfl },
  { C := 3380195, D := 1824768, P := 2103043626631, Q := 1947837615360, lo := 1195164, hi := 2390326, k := 5947890499915, N0 := 50533623160740693279094334342010863285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (471955316039, 1), (4440095271063005670481, 1)], hprime := hprime_6628, heq := rfl },
  { C := 3380195, D := 1824768, P := 2102803675279, Q := 1947615371520, lo := 1195940, hi := 2391876, k := 5943355915315, N0 := 50522092303162630308587975960637326285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (641, 1), (146749, 1), (715973, 1), (31107437463976799087, 1)], hprime := hprime_6629, heq := rfl },
  { C := 3380195, D := 1824768, P := 2102763683387, Q := 1947578330880, lo := 1196069, hi := 2392135, k := 5942600151215, N0 := 50520170621483172910183385060626779985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1504256249, 1), (44925614297388363581981, 1)], hprime := hprime_6630, heq := rfl },
  { C := 3380195, D := 1824768, P := 2102743687441, Q := 1947559810560, lo := 1196134, hi := 2392265, k := 5942222269165, N0 := 50519209794348824899911068413859190035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (78719099363, 1), (26612713952048222755243, 1)], hprime := hprime_6631, heq := rfl },
  { C := 3380195, D := 1824768, P := 2102563723927, Q := 1947393127680, lo := 1196716, hi := 2393430, k := 5938821330715, N0 := 50510562761301113475359582690081376485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (677, 1), (32251, 1), (2210617, 1), (224849679317673097, 1)], hprime := hprime_6632, heq := rfl },
  { C := 3380195, D := 1824768, P := 2102403756359, Q := 1947244965120, lo := 1197235, hi := 2394466, k := 5935798274315, N0 := 50502877131013738996139523349053847285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (61, 1), (1183861838090770283200879790111, 1)], hprime := hprime_6633, heq := rfl },
  { C := 3380195, D := 1824768, P := 2102343768521, Q := 1947189404160, lo := 1197429, hi := 2394855, k := 5934664628165, N0 := 50499995170415161144661767931783039035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2399, 1), (838837, 1), (159904207, 1), (6507832313766149, 1)], hprime := hprime_6634, heq := rfl },
  { C := 3380195, D := 1824768, P := 2102203796899, Q := 1947059761920, lo := 1197883, hi := 2395764, k := 5932019453815, N0 := 50493270915477362232913177367030427785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4831, 1), (80231, 1), (61585848421, 1), (87717463959439, 1)], hprime := hprime_6635, heq := rfl },
  { C := 3380195, D := 1824768, P := 2102143809061, Q := 1947004200960, lo := 1198078, hi := 2396153, k := 5930885807665, N0 := 50490389228986398160034998014513283535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (31, 1), (53, 1), (67, 1), (157, 1), (13023819967503478056747617, 1)], hprime := hprime_6636, heq := rfl },
  { C := 3380195, D := 1824768, P := 2102043829331, Q := 1946911599360, lo := 1198403, hi := 2396803, k := 5928996397415, N0 := 50485586600906533890971083136820485785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1613, 1), (450803, 1), (92874669597540116812651, 1)], hprime := hprime_6637, heq := rfl },
  { C := 3380195, D := 1824768, P := 2101983841493, Q := 1946856038400, lo := 1198598, hi := 2397193, k := 5927862751265, N0 := 50482705133701660840972564636106272735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5059, 1), (7054771, 1), (58655366400671727072301, 1)], hprime := hprime_6638, heq := rfl },
  { C := 3380195, D := 1824768, P := 190084514429, Q := 176056151040, lo := 1198757, hi := 2397511, k := 535991583785, N0 := 412835796849888874183032495971859415, pe := [(5, 1), (7, 1), (59, 1), (219894119521, 1), (909167026255702851271, 1)], hprime := hprime_6639, heq := rfl },
  { C := 3380195, D := 1824768, P := 2101903857709, Q := 1946781957120, lo := 1198858, hi := 2397713, k := 5926351223065, N0 := 50478863305345383204321008798705698535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2757119, 1), (759218512902894995876814211, 1)], hprime := hprime_6640, heq := rfl },
  { C := 3380195, D := 1824768, P := 2101863865817, Q := 1946744916480, lo := 1198988, hi := 2397973, k := 5925595458965, N0 := 50476942445988767141715146092956144235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (558757, 1), (193584187, 1), (217431725146880039, 1)], hprime := hprime_6641, heq := rfl },
  { C := 3380195, D := 1824768, P := 2101663906357, Q := 1946559713280, lo := 1199639, hi := 2399275, k := 5921816638465, N0 := 50467338697420914385884984693715700735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1357351, 1), (7065293, 1), (2867163389, 1), (10873023101, 1)], hprime := hprime_6642, heq := rfl },
  { C := 3380195, D := 1824768, P := 2101503938789, Q := 1946411550720, lo := 1200160, hi := 2400318, k := 5918793582065, N0 := 50459656356424905249859838129732139535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5478397, 1), (381947367810618783961251097, 1)], hprime := hprime_6643, heq := rfl },
  { C := 3380195, D := 1824768, P := 2101483942843, Q := 1946393030400, lo := 1200226, hi := 2400448, k := 5918415700015, N0 := 50458696104916546174646631218947243985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (476589517, 1), (65528385732183352764701, 1)], hprime := hprime_6644, heq := rfl },
  { C := 3380195, D := 1824768, P := 2101443950951, Q := 1946355989760, lo := 1200356, hi := 2400709, k := 5917659935915, N0 := 50456775629310589402080175003852819285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (191, 1), (311, 1), (323155813809944128410781051, 1)], hprime := hprime_6645, heq := rfl },
  { C := 3380195, D := 1824768, P := 2101303979329, Q := 1946226347520, lo := 1200813, hi := 2401623, k := 5915014761565, N0 := 50450054252502735165627133119013680035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (161641, 1), (12942639146334490226319383849, 1)], hprime := hprime_6646, heq := rfl },
  { C := 3380195, D := 1824768, P := 2101263987437, Q := 1946189306880, lo := 1200943, hi := 2401884, k := 5914258997465, N0 := 50448133941361346660220422542771453735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (27260771, 1), (548854593697, 1), (139817780005247, 1)], hprime := hprime_6647, heq := rfl },
  { C := 3380195, D := 1824768, P := 2101144011761, Q := 1946078184960, lo := 1201335, hi := 2402668, k := 5911991705165, N0 := 50442373227223272166879951665847706035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (13176593, 1), (1211808006736838637443323, 1)], hprime := hprime_6648, heq := rfl },
  { C := 3380195, D := 1824768, P := 2101004040139, Q := 1945948542720, lo := 1201793, hi := 2403583, k := 5909346530815, N0 := 50435652809792066155525426007646390785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3323, 1), (629390290615717758709791263233, 1)], hprime := hprime_6649, heq := rfl },
  { C := 3380195, D := 1824768, P := 2100964048247, Q := 1945911502080, lo := 1201924, hi := 2403845, k := 5908590766715, N0 := 50433732772758291428718291496157828485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (298769187955085995253211051190177, 1)], hprime := hprime_6650, heq := rfl },
  { C := 3380195, D := 1824768, P := 2100884064463, Q := 1945837420800, lo := 1202186, hi := 2404369, k := 5907079238515, N0 := 50429892808333787486543852899082169485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (483853, 1), (4322025656906993981493962363, 1)], hprime := hprime_6651, heq := rfl },
  { C := 3380195, D := 1824768, P := 2100844072571, Q := 1945800380160, lo := 1202317, hi := 2404630, k := 5906323474415, N0 := 50427972880943058271176548813495072785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (94747, 1), (11690531, 1), (456834823, 1), (4132618709069, 1)], hprime := hprime_6652, heq := rfl },
  { C := 3380195, D := 1824768, P := 2100704100949, Q := 1945670737920, lo := 1202775, hi := 2405548, k := 5903678300065, N0 := 50421253422888500484920539381931581535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1351069, 1), (1547564796786504572217265961, 1)], hprime := hprime_6653, heq := rfl },
  { C := 3380195, D := 1824768, P := 2100664109057, Q := 1945633697280, lo := 1202906, hi := 2405810, k := 5902922535965, N0 := 50419333659962339536712980935196683235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (60774359, 1), (1186291587534645137927299, 1)], hprime := hprime_6654, heq := rfl },
  { C := 3380195, D := 1824768, P := 2100584125273, Q := 1945559616000, lo := 1203169, hi := 2406334, k := 5901411007765, N0 := 50415494243753063151737694467628352235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (306169, 1), (705437, 1), (158681931289231157833, 1)], hprime := hprime_6655, heq := rfl },
  { C := 3380195, D := 1824768, P := 2100544133381, Q := 1945522575360, lo := 1203300, hi := 2406597, k := 5900655243665, N0 := 50413574590469947714969966446794919535, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (3617, 1), (243197, 1), (26116327837971679431451, 1)], hprime := hprime_6656, heq := rfl },
  { C := 3380195, D := 1824768, P := 2100284186083, Q := 1945281811200, lo := 1204153, hi := 2408304, k := 5895742777015, N0 := 50401097734979442156428356521827014985, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (122202727, 1), (42439160616520292229719, 1)], hprime := hprime_6657, heq := rfl },
  { C := 3380195, D := 1824768, P := 2100104222569, Q := 1945115128320, lo := 1204745, hi := 2409487, k := 5892341838565, N0 := 50392460816502679162201227587459403035, pe := [(5, 1), (7, 1), (13, 1), (17, 3), (53, 1), (52082137, 1), (8166627386902936242289, 1)], hprime := hprime_6658, heq := rfl },
  { C := 3380195, D := 1824768, P := 2099944255001, Q := 1944966965760, lo := 1205272, hi := 2410541, k := 5889318782165, N0 := 50384784176945036621047263170352053035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (733, 1), (122880648557, 1), (1008548599882843543, 1)], hprime := hprime_6659, heq := rfl },
  { C := 3380195, D := 1824768, P := 2099884267163, Q := 1944911404800, lo := 1205469, hi := 2410936, k := 5888185136015, N0 := 50381905587870108246344293349551311985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (18772459227583267, 1), (111292565476725817, 1)], hprime := hprime_6660, heq := rfl },
  { C := 3380195, D := 1824768, P := 2099764291487, Q := 1944800282880, lo := 1205865, hi := 2411727, k := 5885917843715, N0 := 50376148656417103897677972166228127485, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (2248268801, 1), (4204333788848454365659, 1)], hprime := hprime_6661, heq := rfl },
  { C := 3380195, D := 1824768, P := 2099684307703, Q := 1944726201600, lo := 1206129, hi := 2412254, k := 5884406315515, N0 := 50372310884853510184300142087181780485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (595271, 1), (3509052641446567900266976609, 1)], hprime := hprime_6662, heq := rfl },
  { C := 3380195, D := 1824768, P := 76234970033, Q := 70608778240, lo := 1206568, hi := 2413133, k := 213572200205, N0 := 66403709013925912077275556449278195, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (4561, 1), (18310727, 1), (2976697733, 1), (25524233473, 1)], hprime := hprime_6663, heq := rfl },
  { C := 3380195, D := 1824768, P := 2099444356351, Q := 1944503957760, lo := 1206921, hi := 2413839, k := 5879871730915, N0 := 50360798447307093135685295257254464285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (521, 1), (481141, 1), (165668911, 1), (50286827015735029, 1)], hprime := hprime_6664, heq := rfl },
  { C := 3380195, D := 1824768, P := 2099404364459, Q := 1944466917120, lo := 1207053, hi := 2414103, k := 5879115966815, N0 := 50358879835632910057595956282484954785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (2899483, 1), (34605749, 1), (312932803, 1), (801291973, 1)], hprime := hprime_6665, heq := rfl },
  { C := 3380195, D := 1824768, P := 2099344376621, Q := 1944411356160, lo := 1207251, hi := 2414500, k := 5877982320665, N0 := 50356001986648538885111841836519106535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (1013, 1), (9080895399847530893144040259, 1)], hprime := hprime_6666, heq := rfl },
  { C := 3380195, D := 1824768, P := 2099284388783, Q := 1944355795200, lo := 1207450, hi := 2414896, k := 5876848674515, N0 := 50353124219896451846207600209979357485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (13789, 1), (385159, 1), (56165327256262872956827, 1)], hprime := hprime_6667, heq := rfl },
  { C := 3380195, D := 1824768, P := 2099164413107, Q := 1944244673280, lo := 1207847, hi := 2415690, k := 5874581382215, N0 := 50347368933089130169138735415178156985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (765461, 1), (73147709, 1), (329979737971107347, 1)], hprime := hprime_6668, heq := rfl },
  { C := 3380195, D := 1824768, P := 2099104425269, Q := 1944189112320, lo := 1208045, hi := 2416088, k := 5873447736065, N0 := 50344491413033895530974112246916705535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1223, 1), (144161, 1), (147201319, 1), (80441238197492437, 1)], hprime := hprime_6669, heq := rfl },
  { C := 3380195, D := 1824768, P := 2098964453647, Q := 1944059470080, lo := 1208509, hi := 2417015, k := 5870802561715, N0 := 50337777519363897450289496929852593485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (947, 1), (608117, 1), (43670840944581213909067, 1)], hprime := hprime_6670, heq := rfl },
  { C := 3380195, D := 1824768, P := 2098864473917, Q := 1943966868480, lo := 1208841, hi := 2417678, k := 5868913151465, N0 := 50332982155135798314114347768131891735, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (347, 1), (182887, 1), (2930593, 1), (229034811899956193, 1)], hprime := hprime_6671, heq := rfl },
  { C := 3380195, D := 1824768, P := 2098844477971, Q := 1943948348160, lo := 1208907, hi := 2417811, k := 5868535269415, N0 := 50332023109700939864739275542263117785, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (599, 1), (223131424593053, 1), (363162590129579, 1)], hprime := hprime_6672, heq := rfl },
  { C := 3380195, D := 1824768, P := 1815161992069, Q := 1681200568320, lo := 12089318, hi := 24178632, k := 507522626065, N0 := 37645608755367671332751737264630615535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (83, 1), (5303, 1), (58143009015180779436719381, 1)], hprime := hprime_6673, heq := rfl },
  { C := 3380195, D := 1824768, P := 2098744498241, Q := 1943855746560, lo := 1209239, hi := 2418474, k := 5866645859165, N0 := 50327228019580454507163702445296080035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (641051, 1), (3139383749195580698061007, 1)], hprime := hprime_6674, heq := rfl },
  { C := 3380195, D := 1824768, P := 2098444559051, Q := 1943577941760, lo := 1210235, hi := 2420467, k := 5860977628415, N0 := 50312844119757067327434863478163286785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (281, 1), (63409, 1), (15759378307, 1), (1061444416395479, 1)], hprime := hprime_6675, heq := rfl },
  { C := 3380195, D := 1824768, P := 1815122000177, Q := 1681163527680, lo := 12107080, hi := 24214158, k := 506766861965, N0 := 37643949942889827611340592463383845235, pe := [(5, 1), (7, 1), (13, 2), (41, 1), (53, 1), (2928739279919260206144851764733, 1)], hprime := hprime_6676, heq := rfl },
  { C := 3380195, D := 1824768, P := 2098184611753, Q := 1943337177600, lo := 1211100, hi := 2422197, k := 5856065161765, N0 := 50300379736162988695173964499487094235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (19751, 1), (129593, 1), (3090466619, 1), (1026020845781, 1)], hprime := hprime_6677, heq := rfl },
  { C := 3380195, D := 1824768, P := 2098144619861, Q := 1943300136960, lo := 1211233, hi := 2422464, k := 5855309397665, N0 := 50298462275740783487202844996682973535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (89, 1), (1330677098159, 1), (288718702707353119, 1)], hprime := hprime_6678, heq := rfl },
  { C := 3380195, D := 1824768, P := 2098084632023, Q := 1943244576000, lo := 1211433, hi := 2422864, k := 5854175751515, N0 := 50295586153634379119896059758665208485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (41838107, 1), (209317639, 1), (8212336872379567, 1)], hprime := hprime_6679, heq := rfl },
  { C := 3380195, D := 1824768, P := 2097944660401, Q := 1943114933760, lo := 1211900, hi := 2423797, k := 5851530577165, N0 := 50288875521844985004546399612169698035, pe := [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (1951, 1), (7841, 1), (22811, 1), (1837481, 1), (13167150525187, 1)], hprime := hprime_6680, heq := rfl },
  { C := 3380195, D := 1824768, P := 2097784692833, Q := 1942966771200, lo := 1212434, hi := 2424865, k := 5848507520765, N0 := 50281206776586619287060225859967871235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2085059372862808181093104949615089, 1)], hprime := hprime_6681, heq := rfl },
  { C := 3380195, D := 1824768, P := 2097764696887, Q := 1942948250880, lo := 1212501, hi := 2424999, k := 5848129638715, N0 := 50280248224545465639164390550655692485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (3989, 1), (24470243429, 1), (736562870854626811, 1)], hprime := hprime_6682, heq := rfl },
  { C := 3380195, D := 1824768, P := 2097704709049, Q := 1942892689920, lo := 1212701, hi := 2425400, k := 5846995992565, N0 := 50277372623243527451196799835669889035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (197, 1), (2437, 1), (140088298031457229940851951, 1)], hprime := hprime_6683, heq := rfl },
  { C := 3380195, D := 1824768, P := 2097664717157, Q := 1942855649280, lo := 1212835, hi := 2425667, k := 5846240228465, N0 := 50275455601393504288985002036471630735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (156346997, 1), (13334575804647284072729537, 1)], hprime := hprime_6684, heq := rfl },
  { C := 3380195, D := 1824768, P := 2097584733373, Q := 1942781568000, lo := 1213102, hi := 2426202, k := 5844728700265, N0 := 50271621667336503476001236863976579735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1483, 1), (532621, 1), (2639223636482770286273123, 1)], hprime := hprime_6685, heq := rfl },
  { C := 3380195, D := 1824768, P := 2097464757697, Q := 1942670446080, lo := 1213504, hi := 2427004, k := 5842461407965, N0 := 50265871040358616035125165169987667235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (277, 1), (1249, 1), (88651, 1), (144906296653319991947, 1)], hprime := hprime_6686, heq := rfl },
  { C := 3380195, D := 1824768, P := 2097284794183, Q := 1942503763200, lo := 1214106, hi := 2428210, k := 5839060469515, N0 := 50257245716633915875660103774700042485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (10579013992098756040095545514187, 1)], hprime := hprime_6687, heq := rfl },
  { C := 3380195, D := 1824768, P := 2097244802291, Q := 1942466722560, lo := 1214240, hi := 2428478, k := 5838304705415, N0 := 50255329078534552003487712466156913785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (1049, 1), (13156562082840948284670150941, 1)], hprime := hprime_6688, heq := rfl },
  { C := 3380195, D := 1824768, P := 2097004850939, Q := 1942244478720, lo := 1215045, hi := 2430087, k := 5833770120815, N0 := 50243830017439687350532177596208400785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (751, 1), (16447, 1), (11410807, 1), (48151975198950703, 1)], hprime := hprime_6689, heq := rfl },
  { C := 3380195, D := 1824768, P := 2096764899587, Q := 1942022234880, lo := 1215851, hi := 2431699, k := 5829235536215, N0 := 50232332272061368834854607837077474985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (743, 1), (2401727, 1), (166757579376954293263357, 1)], hprime := hprime_6690, heq := rfl },
  { C := 3380195, D := 1824768, P := 2096744903641, Q := 1942003714560, lo := 1215918, hi := 2431834, k := 5828857654165, N0 := 50231374186003158610578051837846525035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (46834244713, 1), (44475851579449112459393, 1)], hprime := hprime_6691, heq := rfl },
  { C := 3380195, D := 1824768, P := 1815002024501, Q := 1681052405760, lo := 12160687, hi := 24321372, k := 504499569665, N0 := 37638973724742387469986818911446465535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (191, 1), (15907, 1), (23887, 1), (147209, 1), (2062657, 1), (10118306521, 1)], hprime := hprime_6692, heq := rfl },
  { C := 3380195, D := 1824768, P := 2096644923911, Q := 1941911112960, lo := 1216255, hi := 2432506, k := 5826968243915, N0 := 50226583892765914378495059874068607285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (128111, 1), (45527771, 1), (422773231, 1), (64972971913, 1)], hprime := hprime_6693, heq := rfl },
  { C := 3380195, D := 1824768, P := 2096584936073, Q := 1941855552000, lo := 1216457, hi := 2432910, k := 5825834597765, N0 := 50223709826466613350685095121703322235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167352083, 1), (12444871040477832978901283, 1)], hprime := hprime_6694, heq := rfl },
  { C := 3380195, D := 1824768, P := 2096444964451, Q := 1941725909760, lo := 1216928, hi := 2433853, k := 5823189423415, N0 := 50217003991560460360828016108396931785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (479, 1), (41557750030703, 1), (104610672125813507, 1)], hprime := hprime_6695, heq := rfl },
  { C := 3380195, D := 1824768, P := 2096265000937, Q := 1941559226880, lo := 1217534, hi := 2435066, k := 5819788484965, N0 := 50208382861682251013936468503840366235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (43, 1), (53, 1), (1621, 1), (757543, 1), (1714361367243811247167, 1)], hprime := hprime_6696, heq := rfl },
  { C := 3380195, D := 1824768, P := 2096165021207, Q := 1941466625280, lo := 1217872, hi := 2435741, k := 5817899074715, N0 := 50203593664875461896251780799077104485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1373, 1), (797747, 1), (1900692332232858878583169, 1)], hprime := hprime_6697, heq := rfl },
  { C := 3380195, D := 1824768, P := 2096045045531, Q := 1941355503360, lo := 1218277, hi := 2436551, k := 5815631782415, N0 := 50197846930225690111489689224590220785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (131, 1), (167, 1), (14797, 1), (72115465969, 1), (4693041213001, 1)], hprime := hprime_6698, heq := rfl },
  { C := 3380195, D := 1824768, P := 2095965061747, Q := 1941281422080, lo := 1218547, hi := 2437091, k := 5814120254215, N0 := 50194015956530918107381345551434740985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1662869438071553, 1), (1251718083961795363, 1)], hprime := hprime_6699, heq := rfl },
  { C := 3380195, D := 1824768, P := 2095805094179, Q := 1941133259520, lo := 1219088, hi := 2438173, k := 5811097197815, N0 := 50186354447713556144923979908729643785, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (1777, 1), (1803946939, 1), (28226651438962244111, 1)], hprime := hprime_6700, heq := rfl },
  { C := 3380195, D := 1824768, P := 2095785098233, Q := 1941114739200, lo := 1219156, hi := 2438308, k := 5810719315765, N0 := 50185396800227527966406745613104556235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (7103, 1), (15649, 1), (2674629626004068453717041, 1)], hprime := hprime_6701, heq := rfl },
  { C := 3380195, D := 1824768, P := 2095545146881, Q := 1940892495360, lo := 1219968, hi := 2439933, k := 5806184731165, N0 := 50173905743074985648558831833963032035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2080609817253783356772085085381009, 1)], hprime := hprime_6702, heq := rfl },
  { C := 3380195, D := 1824768, P := 2095385179313, Q := 1940744332800, lo := 1220510, hi := 2441018, k := 5803161674765, N0 := 50166245769260260846259092153878453235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (262733460953633, 1), (7917880601006624033, 1)], hprime := hprime_6703, heq := rfl },
  { C := 3380195, D := 1824768, P := 2095365183367, Q := 1940725812480, lo := 1220578, hi := 2441153, k := 5802783792715, N0 := 50165288313649562312761561103580930485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2287, 1), (5412047, 1), (24009896183965604662993, 1)], hprime := hprime_6704, heq := rfl },
  { C := 3380195, D := 1824768, P := 57269417173, Q := 53042895360, lo := 1220726, hi := 2441449, k := 158579464225, N0 := 37473943052823356534630137847441375, pe := [(5, 3), (7, 1), (13, 2), (253416352005567922465799748757, 1)], hprime := hprime_6705, heq := rfl },
  { C := 3380195, D := 1824768, P := 2095265203637, Q := 1940633210880, lo := 1220918, hi := 2441832, k := 5800894382465, N0 := 50160501172649876534573693884470148735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (273919, 1), (7593682646998566561324375931, 1)], hprime := hprime_6706, heq := rfl },
  { C := 3380195, D := 1824768, P := 2095245207691, Q := 1940614690560, lo := 1220985, hi := 2441968, k := 5800516500415, N0 := 50159543771860700756796078047123358785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (64661, 1), (32167987744078037962948443919, 1)], hprime := hprime_6707, heq := rfl },
  { C := 3380195, D := 1824768, P := 2095205215799, Q := 1940577649920, lo := 1221121, hi := 2442239, k := 5799760736315, N0 := 50157628997693110579100803978905145285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2607888649517087, 1), (797555085074244857, 1)], hprime := hprime_6708, heq := rfl },
  { C := 3380195, D := 1824768, P := 2095065244177, Q := 1940448007680, lo := 1221597, hi := 2443191, k := 5797115561965, N0 := 50150927575919539424696899608132745235, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (851273, 1), (46094273581692376255703381, 1)], hprime := hprime_6709, heq := rfl },
  { C := 3380195, D := 1824768, P := 2095005256339, Q := 1940392446720, lo := 1221801, hi := 2443598, k := 5795981915815, N0 := 50148055675070387247823585767321405785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2969, 1), (41200995928769192596505715083, 1)], hprime := hprime_6710, heq := rfl },
  { C := 3380195, D := 1824768, P := 2094905276609, Q := 1940299845120, lo := 1222141, hi := 2444279, k := 5794092505565, N0 := 50143269356393542805434446742471616035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (109, 1), (76369, 1), (13147045854517600668295591, 1)], hprime := hprime_6711, heq := rfl },
  { C := 3380195, D := 1824768, P := 1814862052879, Q := 1680922763520, lo := 12223841, hi := 24447679, k := 501854395315, N0 := 37633168552633588202616773465729246285, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (17149131361235466595555989029549, 1)], hprime := hprime_6712, heq := rfl },
  { C := 3380195, D := 1824768, P := 2094765304987, Q := 1940170202880, lo := 1222617, hi := 2445232, k := 5791447331215, N0 := 50136568893996619876129058598337039985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5659, 1), (25583087018063, 1), (14360669963627167, 1)], hprime := hprime_6713, heq := rfl },
  { C := 3380195, D := 1824768, P := 2094545349581, Q := 1939966479360, lo := 1223367, hi := 2446731, k := 5787290628665, N0 := 50126040500499437885170621099812654535, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (1487, 1), (2789, 1), (1216671366439, 1), (9580207346419, 1)], hprime := hprime_6714, heq := rfl },
  { C := 3380195, D := 1824768, P := 2094345390121, Q := 1939781276160, lo := 1224049, hi := 2448096, k := 5783511808165, N0 := 50116470193060466118488739600519219035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (1297, 1), (29759, 1), (78079, 1), (489823, 1), (4034001506851, 1)], hprime := hprime_6715, heq := rfl },
  { C := 3380195, D := 1824768, P := 2094285402283, Q := 1939725715200, lo := 1224254, hi := 2448506, k := 5782378162015, N0 := 50113599278998723544573899592821069985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (382939568623, 1), (187128565366135406617, 1)], hprime := hprime_6716, heq := rfl },
  { C := 3380195, D := 1824768, P := 2094165426607, Q := 1939614593280, lo := 1224664, hi := 2449326, k := 5780110869715, N0 := 50107857697572090797483838035703069485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2077870939148749359215585238884639, 1)], hprime := hprime_6717, heq := rfl },
  { C := 3380195, D := 1824768, P := 2094065446877, Q := 1939521991680, lo := 1225006, hi := 2450010, k := 5778221459465, N0 := 50103073297648542805291731464128927735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (34596629, 1), (74913247, 1), (2233007828092417, 1)], hprime := hprime_6718, heq := rfl },
  { C := 3380195, D := 1824768, P := 2093985463093, Q := 1939447910400, lo := 1225280, hi := 2450557, k := 5776709931265, N0 := 50099245942174272678697791845721812735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (83, 1), (47495800900042167784682150729, 1)], hprime := hprime_6719, heq := rfl },
  { C := 3380195, D := 1824768, P := 2093885483363, Q := 1939355308800, lo := 1225622, hi := 2451242, k := 5774820521015, N0 := 50094461953412145354405049371278166985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (593, 1), (51991, 1), (232597, 1), (1714300949, 1), (168977317501, 1)], hprime := hprime_6720, heq := rfl },
  { C := 3380195, D := 1824768, P := 2093585544173, Q := 1939077504000, lo := 1226651, hi := 2453299, k := 5769152290265, N0 := 50080111357663832274524702271715549735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7236319, 1), (286985738863766620052472931, 1)], hprime := hprime_6721, heq := rfl },
  { C := 3380195, D := 1824768, P := 2093505560389, Q := 1939003422720, lo := 1226926, hi := 2453848, k := 5767640762065, N0 := 50076284879333926239449406060520159535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (23006749, 1), (3924295882643984172285967, 1)], hprime := hprime_6722, heq := rfl },
  { C := 3380195, D := 1824768, P := 1814762073149, Q := 1680830161920, lo := 12269360, hi := 24538717, k := 499964985065, N0 := 37629022275234916790237745640684896535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (849119, 1), (31530391, 1), (58282443675653646821, 1)], hprime := hprime_6723, heq := rfl },
  { C := 3380195, D := 1824768, P := 2093385584713, Q := 1938892300800, lo := 1227338, hi := 2454672, k := 5765373469765, N0 := 50070545435946680965436037808480738235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (5353680571, 1), (9308287669, 1), (2192901897269, 1)], hprime := hprime_6724, heq := rfl },
  { C := 3380195, D := 1824768, P := 2093285604983, Q := 1938799699200, lo := 1227681, hi := 2455360, k := 5763484059515, N0 := 50065762817722622534141175657805412485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (167, 1), (367, 1), (1452300737, 1), (178050493825465733, 1)], hprime := hprime_6725, heq := rfl },
  { C := 3380195, D := 1824768, P := 2093165629307, Q := 1938688577280, lo := 1228094, hi := 2456185, k := 5761216767215, N0 := 50060023977372127573046874748224051985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (210731, 1), (363939943, 1), (27067343613749914583, 1)], hprime := hprime_6726, heq := rfl },
  { C := 3380195, D := 1824768, P := 2093145633361, Q := 1938670056960, lo := 1228163, hi := 2456323, k := 5760838885165, N0 := 50059067535959600020367775137515086035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (188042587, 1), (11039242458337643360987507, 1)], hprime := hprime_6727, heq := rfl },
  { C := 3380195, D := 1824768, P := 2093105641469, Q := 1938633016320, lo := 1228301, hi := 2456598, k := 5760083121065, N0 := 50057154680545306292869533522572520535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1888104989, 1), (1099392459771088750551281, 1)], hprime := hprime_6728, heq := rfl },
  { C := 3380195, D := 1824768, P := 2093045653631, Q := 1938577455360, lo := 1228507, hi := 2457011, k := 5758949474915, N0 := 50054285465950769146272065116347088285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (41, 1), (53, 1), (257, 1), (3192529, 1), (43012699, 1), (62370271983779, 1)], hprime := hprime_6729, heq := rfl },
  { C := 3380195, D := 1824768, P := 2092905682009, Q := 1938447813120, lo := 1228990, hi := 2457976, k := 5756304300565, N0 := 50047590951689065212577477577367021035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5821, 1), (23138785331, 1), (15408407480356661359, 1)], hprime := hprime_6730, heq := rfl },
  { C := 3380195, D := 1824768, P := 2092845694171, Q := 1938392252160, lo := 1229196, hi := 2458390, k := 5755170654415, N0 := 50044722011202141844579585235895252785, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (23899747, 1), (400145537096454392307041, 1)], hprime := hprime_6731, heq := rfl },
  { C := 3380195, D := 1824768, P := 2092745714441, Q := 1938299650560, lo := 1229541, hi := 2459080, k := 5753281244165, N0 := 50039940626462345416982815376611415035, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (27043, 1), (47320087, 1), (4023685896223980583, 1)], hprime := hprime_6732, heq := rfl },
  { C := 3380195, D := 1824768, P := 2092685726603, Q := 1938244089600, lo := 1229748, hi := 2459494, k := 5752147598015, N0 := 50037071905261513071864583886942577985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2074935596320195441503818531492539, 1)], hprime := hprime_6733, heq := rfl },
  { C := 3380195, D := 1824768, P := 2092565750927, Q := 1938132967680, lo := 1230163, hi := 2460323, k := 5749880305715, N0 := 50031334709556700782367739365883201485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (765690641, 1), (387082416726834712672697, 1)], hprime := hprime_6734, heq := rfl },
  { C := 3380195, D := 1824768, P := 2092265811737, Q := 1937855162880, lo := 1231200, hi := 2462397, k := 5744212074965, N0 := 50016993159359642396273402403191496235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1122529, 1), (42919581947761, 1), (43050406933081, 1)], hprime := hprime_6735, heq := rfl },
  { C := 3380195, D := 1824768, P := 2092245815791, Q := 1937836642560, lo := 1231269, hi := 2462536, k := 5743834192915, N0 := 50016037129108535511493666889613026285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (8282065309241, 1), (13180435514288402221, 1)], hprime := hprime_6736, heq := rfl },
  { C := 3380195, D := 1824768, P := 2092205823899, Q := 1937799601920, lo := 1231408, hi := 2462813, k := 5743078428815, N0 := 50014125096017083119794153468931452785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1217, 1), (1704177517514153307097348127627, 1)], hprime := hprime_6737, heq := rfl },
  { C := 3380195, D := 1824768, P := 2092145836061, Q := 1937744040960, lo := 1231616, hi := 2463228, k := 5741944782665, N0 := 50011257114906807976894777354097508535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (296266444210223678071708642244587, 1)], hprime := hprime_6738, heq := rfl },
  { C := 3380195, D := 1824768, P := 2092065852277, Q := 1937669959680, lo := 1231893, hi := 2463783, k := 5740433254465, N0 := 50007433268009994216375411364537292735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2073706542318473739016189565189189, 1)], hprime := hprime_6739, heq := rfl },
  { C := 3380195, D := 1824768, P := 1814642097473, Q := 1680719040000, lo := 12324439, hi := 24648875, k := 497697692765, N0 := 37624047043874886251842445921860707235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (6553, 1), (303001207, 1), (2073263519635460221, 1)], hprime := hprime_6740, heq := rfl },
  { C := 3380195, D := 1824768, P := 2091905884709, Q := 1937521797120, lo := 1232448, hi := 2464893, k := 5737410198065, N0 := 49999786012788548741096001089022723535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (487, 1), (15369939185605423732030652791, 1)], hprime := hprime_6741, heq := rfl },
  { C := 3380195, D := 1824768, P := 2091845896871, Q := 1937466236160, lo := 1232656, hi := 2465309, k := 5736276551915, N0 := 49996918442839694266095989071319275285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (15175252147665133, 1), (136621816476693523, 1)], hprime := hprime_6742, heq := rfl },
  { C := 3380195, D := 1824768, P := 2091785909033, Q := 1937410675200, lo := 1232864, hi := 2465726, k := 5735142905765, N0 := 49994050955123123924675849873041926235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2073151605022729584270199040972089, 1)], hprime := hprime_6743, heq := rfl },
  { C := 3380195, D := 1824768, P := 2091705925249, Q := 1937336593920, lo := 1233142, hi := 2466281, k := 5733631377565, N0 := 49990227766084583232795466438890504035, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (47138057, 1), (70589891, 1), (1652503205212891, 1)], hprime := hprime_6744, heq := rfl },
  { C := 3380195, D := 1824768, P := 1814622101527, Q := 1680700519680, lo := 12333668, hi := 24667332, k := 497319810715, N0 := 37623217870627436102946513176277936485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (503, 1), (14011, 1), (78277, 1), (83233, 1), (5176937, 1), (21379157, 1)], hprime := hprime_6745, heq := rfl },
  { C := 3380195, D := 1824768, P := 2091605945519, Q := 1937243992320, lo := 1233490, hi := 2466976, k := 5731741967315, N0 := 49985448985367117701894669194766474285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (31, 3), (53, 1), (331, 1), (454409, 1), (27211182190137250843, 1)], hprime := hprime_6746, heq := rfl },
  { C := 3380195, D := 1824768, P := 2091585949573, Q := 1937225472000, lo := 1233559, hi := 2467115, k := 5731364085265, N0 := 49984493256634385973574467352417034735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (311, 1), (2111, 1), (85627, 1), (33667840277, 1), (156449931853, 1)], hprime := hprime_6747, heq := rfl },
  { C := 3380195, D := 1824768, P := 2091465973897, Q := 1937114350080, lo := 1233977, hi := 2467950, k := 5729096792965, N0 := 49978759076113325248672959543647962235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (151, 1), (1049, 1), (1321, 1), (36343, 1), (10392983, 1), (175993119811, 1)], hprime := hprime_6748, heq := rfl },
  { C := 3380195, D := 1824768, P := 2091365994167, Q := 1937021748480, lo := 1234325, hi := 2468646, k := 5727207382715, N0 := 49973980843611087274971314429031260485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (30079729, 1), (68894215713213611196186391, 1)], hprime := hprime_6749, heq := rfl },
  { C := 3380195, D := 1824768, P := 2091306006329, Q := 1936966187520, lo := 1234534, hi := 2469064, k := 5726073736565, N0 := 49971114013752790002190157786162705035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (8669, 1), (55763, 1), (893578951, 1), (685307779187071, 1)], hprime := hprime_6750, heq := rfl },
  { C := 3380195, D := 1824768, P := 2091166034707, Q := 1936836545280, lo := 1235022, hi := 2470040, k := 5723428562215, N0 := 49964425063875645774066964361682016985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (295989011367410004289369179595877, 1)], hprime := hprime_6751, heq := rfl },
  { C := 3380195, D := 1824768, P := 2091046059031, Q := 1936725423360, lo := 1235440, hi := 2470877, k := 5721161269915, N0 := 49958692034606562919283676024878333285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1283, 1), (78987729265409, 1), (20442664824205997, 1)], hprime := hprime_6752, heq := rfl },
  { C := 3380195, D := 1824768, P := 2090806107679, Q := 1936503179520, lo := 1236278, hi := 2472553, k := 5716626685315, N0 := 49947226962855806812675573184384156285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (131, 1), (337, 1), (562579728707, 1), (2875681884146899, 1)], hprime := hprime_6753, heq := rfl },
  { C := 3380195, D := 1824768, P := 2090466176597, Q := 1936188334080, lo := 1237468, hi := 2474933, k := 5710202690465, N0 := 49930987030126462209140610825743344735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (295790924617910975439949117773427, 1)], hprime := hprime_6754, heq := rfl },
  { C := 3380195, D := 1824768, P := 2090286213083, Q := 1936021651200, lo := 1238099, hi := 2476194, k := 5706801752015, N0 := 49922390487701208802631036229590439985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (5591, 1), (16098698927596377295643840923, 1)], hprime := hprime_6755, heq := rfl },
  { C := 3380195, D := 1824768, P := 2090206229299, Q := 1935947569920, lo := 1238379, hi := 2476756, k := 5705290223815, N0 := 49918570039738805896746413442975657785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 2), (9288264341, 1), (59893629680952722719, 1)], hprime := hprime_6756, heq := rfl },
  { C := 3380195, D := 1824768, P := 2089966277947, Q := 1935725326080, lo := 1239222, hi := 2478441, k := 5700755639215, N0 := 49907109572995961270611188490343035985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (263, 1), (379, 1), (71849, 1), (14535841, 1), (36080097510073, 1)], hprime := hprime_6757, heq := rfl },
  { C := 3380195, D := 1824768, P := 2089866298217, Q := 1935632724480, lo := 1239574, hi := 2479144, k := 5698866228965, N0 := 49902334766838895529404244185147134235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (66089, 1), (44324723, 1), (2045746319, 1), (345307975973, 1)], hprime := hprime_6758, heq := rfl },
  { C := 3380195, D := 1824768, P := 2089786314433, Q := 1935558643200, lo := 1239855, hi := 2479707, k := 5697354700765, N0 := 49898515086377811203598434379842611235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7592477, 1), (120543119, 1), (1437604097, 1), (1572661099, 1)], hprime := hprime_6759, heq := rfl },
  { C := 3380195, D := 1824768, P := 2089546363081, Q := 1935336399360, lo := 1240700, hi := 2481397, k := 5692820116165, N0 := 49887056922138922317699648371140767035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (29053729, 1), (71203072765672769500187321, 1)], hprime := hprime_6760, heq := rfl },
  { C := 3380195, D := 1824768, P := 2089506371189, Q := 1935299358720, lo := 1240841, hi := 2481679, k := 5692064352065, N0 := 49885147356015993933396319533242169535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2068635594278083928401257289373509, 1)], hprime := hprime_6761, heq := rfl },
  { C := 3380195, D := 1824768, P := 2089486375243, Q := 1935280838400, lo := 1240912, hi := 2481820, k := 5691686470015, N0 := 49884192586659910430174633917530553985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (123675829, 1), (2389421740299208897511513, 1)], hprime := hprime_6762, heq := rfl },
  { C := 3380195, D := 1824768, P := 189973424273, Q := 175953254400, lo := 1241131, hi := 2482258, k := 517389485165, N0 := 412353382930459479134659155673938835, pe := [(5, 1), (7, 2), (19, 1), (31, 1), (7907, 1), (174101, 1), (2862551561, 1), (725139996661, 1)], hprime := hprime_6763, heq := rfl },
  { C := 3380195, D := 1824768, P := 2089206431999, Q := 1935021553920, lo := 1241900, hi := 2483796, k := 5686396121315, N0 := 49870826775051389610169551524205760285, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (383, 1), (36013, 1), (45841, 1), (138778631, 1), (177203748247, 1)], hprime := hprime_6764, heq := rfl },
  { C := 3380195, D := 1824768, P := 2089186436053, Q := 1935003033600, lo := 1241970, hi := 2483938, k := 5686018239265, N0 := 49869872142749112996247653940870976735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6829, 1), (25309, 1), (164117, 1), (72906343989776563897, 1)], hprime := hprime_6765, heq := rfl },
  { C := 3380195, D := 1824768, P := 2088906492809, Q := 1934743749120, lo := 1242960, hi := 2485918, k := 5680727890565, N0 := 49856508249893888626439604000821831035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (5479, 1), (16406103849474665784592965977, 1)], hprime := hprime_6766, heq := rfl },
  { C := 3380195, D := 1824768, P := 2088886496863, Q := 1934725228800, lo := 1243031, hi := 2486059, k := 5680350008515, N0 := 49855553754645418901817494449863879485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (113, 1), (39600263016653, 1), (27176957978129803, 1)], hprime := hprime_6767, heq := rfl },
  { C := 3380195, D := 1824768, P := 2088846504971, Q := 1934688188160, lo := 1243173, hi := 2486343, k := 5679594244415, N0 := 49853644791559240830433232954423342785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (631, 1), (159853, 1), (1576580483049384986402101, 1)], hprime := hprime_6768, heq := rfl },
  { C := 3380195, D := 1824768, P := 2088646545511, Q := 1934502984960, lo := 1243881, hi := 2487760, k := 5675815423915, N0 := 49844100524343578030711077606727987285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (18982297, 1), (3003631382833, 1), (5178846746537, 1)], hprime := hprime_6769, heq := rfl },
  { C := 3380195, D := 1824768, P := 2088486577943, Q := 1934354822400, lo := 1244449, hi := 2488895, k := 5672792367515, N0 := 49836465768429320859572335883980496485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (149, 1), (349, 1), (41947, 1), (383099, 1), (85278264245970347, 1)], hprime := hprime_6770, heq := rfl },
  { C := 3380195, D := 1824768, P := 2088466581997, Q := 1934336302080, lo := 1244520, hi := 2489037, k := 5672414485465, N0 := 49835511465056180779969929578350109735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (338583979, 1), (6103588542326061848715191, 1)], hprime := hprime_6771, heq := rfl },
  { C := 3380195, D := 1824768, P := 2088346606321, Q := 1934225180160, lo := 1244946, hi := 2489889, k := 5670147193165, N0 := 49829785836692669947375194989895354035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (24097, 1), (487741, 1), (175812403992498001001717, 1)], hprime := hprime_6772, heq := rfl },
  { C := 3380195, D := 1824768, P := 2088006675239, Q := 1933910334720, lo := 1246155, hi := 2492307, k := 5663723198315, N0 := 49813565009264005712230684344584923285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (19458701107471, 1), (106156480257767275129, 1)], hprime := hprime_6773, heq := rfl },
  { C := 3380195, D := 1824768, P := 2087946687401, Q := 1933854773760, lo := 1246369, hi := 2492735, k := 5662589552165, N0 := 49810702784413619919922405589577923035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2683, 1), (5639, 1), (19503591662439917183000651, 1)], hprime := hprime_6774, heq := rfl },
  { C := 3380195, D := 1824768, P := 2087646748211, Q := 1933576968960, lo := 1247439, hi := 2494874, k := 5656921321415, N0 := 49796392893645952962079104105934409785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 2), (36469, 1), (47048453393, 1), (783010425614471, 1)], hprime := hprime_6775, heq := rfl },
  { C := 3380195, D := 1824768, P := 2087566764427, Q := 1933502887680, lo := 1247724, hi := 2495445, k := 5655409793215, N0 := 49792577269977552559547020058984113985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (821, 1), (1153, 1), (2181247142283034618374870703, 1)], hprime := hprime_6776, heq := rfl },
  { C := 3380195, D := 1824768, P := 2087446788751, Q := 1933391765760, lo := 1248153, hi := 2496303, k := 5653142500915, N0 := 49786854108582565734348470053312334285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (81799, 1), (71299519, 1), (353991492391981739639, 1)], hprime := hprime_6777, heq := rfl },
  { C := 3380195, D := 1824768, P := 2087166845507, Q := 1933132481280, lo := 1249154, hi := 2498306, k := 5647852152215, N0 := 49773501344496460775683208342261946985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (61, 1), (63703, 1), (661987, 1), (25882728168045349789, 1)], hprime := hprime_6778, heq := rfl },
  { C := 3380195, D := 1824768, P := 2086966886047, Q := 1932947278080, lo := 1249871, hi := 2499739, k := 5644073331715, N0 := 49763964752293983776749182807669183485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (191, 1), (6287, 1), (1840366799, 1), (133397733310094119, 1)], hprime := hprime_6779, heq := rfl },
  { C := 3380195, D := 1824768, P := 2086866906317, Q := 1932854676480, lo := 1250230, hi := 2500456, k := 5642183921465, N0 := 49759196798827262500531640121314881735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (479, 1), (599, 1), (7191570783788466581282435509, 1)], hprime := hprime_6780, heq := rfl },
  { C := 3380195, D := 1824768, P := 2086786922533, Q := 1932780595200, lo := 1250517, hi := 2501030, k := 5640672393265, N0 := 49755382600518453746717351611083638735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (383, 1), (11027, 1), (22828711, 1), (21400073509879925039, 1)], hprime := hprime_6781, heq := rfl },
  { C := 3380195, D := 1824768, P := 2086566967127, Q := 1932576871680, lo := 1251307, hi := 2502611, k := 5636515690715, N0 := 49744894308965167564876892386020296485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3547, 1), (365063, 1), (1593060389697923395338899, 1)], hprime := hprime_6782, heq := rfl },
  { C := 3380195, D := 1824768, P := 2086546971181, Q := 1932558351360, lo := 1251379, hi := 2502755, k := 5636137808665, N0 := 49743940882736391576793129487601634535, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (31, 1), (53, 1), (61, 1), (7363589, 1), (1113833337112893607927, 1)], hprime := hprime_6783, heq := rfl },
  { C := 3380195, D := 1824768, P := 2086446991451, Q := 1932465749760, lo := 1251739, hi := 2503474, k := 5634248398415, N0 := 49739173888646318525674103027885156785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (32057, 1), (1706437, 1), (240158804386767325043, 1)], hprime := hprime_6784, heq := rfl },
  { C := 3380195, D := 1824768, P := 1814222182607, Q := 1680330113280, lo := 12521231, hi := 25042460, k := 489762169715, N0 := 37606636324431729575224890717898169485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 2), (2579911, 1), (670884423804131497464949, 1)], hprime := hprime_6785, heq := rfl },
  { C := 3380195, D := 1824768, P := 2086307019829, Q := 1932336107520, lo := 1252243, hi := 2504482, k := 5631603224065, N0 := 49732500480670875544146872474937217535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (431, 1), (907, 1), (3041, 1), (6173702986449466520137, 1)], hprime := hprime_6786, heq := rfl },
  { C := 3380195, D := 1824768, P := 2086247031991, Q := 1932280546560, lo := 1252459, hi := 2504914, k := 5630469577915, N0 := 49729640585735206869934990270336361285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (359, 1), (3037, 1), (145494126459043612420741321, 1)], hprime := hprime_6787, heq := rfl },
  { C := 3380195, D := 1824768, P := 2086147052261, Q := 1932187944960, lo := 1252819, hi := 2505635, k := 5628580167665, N0 := 49724874276914168265314903972504043535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (89651712855816185605774691870483, 1)], hprime := hprime_6788, heq := rfl },
  { C := 3380195, D := 1824768, P := 133321867607, Q := 123482620800, lo := 1252834, hi := 2505664, k := 359708105435, N0 := 203089108950772154243798573271606565, pe := [(5, 1), (7, 1), (23, 2), (193, 1), (56833657894179667863138156647, 1)], hprime := hprime_6789, heq := rfl },
  { C := 3380195, D := 1824768, P := 1814202186661, Q := 1680311592960, lo := 12530762, hi := 25061520, k := 489384287665, N0 := 37605807343059609071348661217642963535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (53773666902213687390662073566521, 1)], hprime := hprime_6790, heq := rfl },
  { C := 3380195, D := 1824768, P := 2085887104963, Q := 1931947180800, lo := 1253757, hi := 2507511, k := 5623667701015, N0 := 49712482942999161629841026250679306985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (244528429, 1), (35073378239, 1), (1220126911277, 1)], hprime := hprime_6791, heq := rfl },
  { C := 3380195, D := 1824768, P := 2085847113071, Q := 1931910140160, lo := 1253902, hi := 2507800, k := 5622911936915, N0 := 49710576720989121344452525402775410285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (89, 1), (3308822640643407198749206694033, 1)], hprime := hprime_6792, heq := rfl },
  { C := 3380195, D := 1824768, P := 2085667149557, Q := 1931743457280, lo := 1254552, hi := 2509101, k := 5619510998465, N0 := 49701999174221502794893572094051420735, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (2564094587, 1), (19605083348011752857767, 1)], hprime := hprime_6793, heq := rfl },
  { C := 3380195, D := 1824768, P := 2085487186043, Q := 1931576774400, lo := 1255204, hi := 2510404, k := 5616110060015, N0 := 49693422367544441447553474160162323985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (25261, 1), (321679, 1), (14917274139752894081993, 1)], hprime := hprime_6794, heq := rfl },
  { C := 3380195, D := 1824768, P := 2085467190097, Q := 1931558254080, lo := 1255276, hi := 2510549, k := 5615732177965, N0 := 49692469434709370260948948178300257235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (197, 1), (33424800869203, 1), (24072705673327483, 1)], hprime := hprime_6795, heq := rfl },
  { C := 3380195, D := 1824768, P := 2085347214421, Q := 1931447132160, lo := 1255711, hi := 2511419, k := 5613464885665, N0 := 49686752029574272786341495532455421535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (33469, 1), (79290855384071, 1), (776403532170991, 1)], hprime := hprime_6796, heq := rfl },
  { C := 3380195, D := 1824768, P := 2085107263069, Q := 1931224888320, lo := 1256581, hi := 2513160, k := 5608930301065, N0 := 49675318206091487440085064073878940535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2059934406223988697494715491348909, 1)], hprime := hprime_6797, heq := rfl },
  { C := 3380195, D := 1824768, P := 2084867311717, Q := 1931002644480, lo := 1257453, hi := 2514904, k := 5604395716465, N0 := 49663885698325248231106597726120046735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (294208617625812317354975253849827, 1)], hprime := hprime_6798, heq := rfl },
  { C := 3380195, D := 1824768, P := 2084767331987, Q := 1930910042880, lo := 1257817, hi := 2515631, k := 5602506306215, N0 := 49659122541741768080381636172954864985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (28817, 1), (90480004969, 1), (34338597794285341, 1)], hprime := hprime_6799, heq := rfl }]
