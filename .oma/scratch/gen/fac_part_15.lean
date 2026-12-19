-- fac_part_15.lean (t387): gap-table entries 6000..6399 (400 entries).
-- hprime_6000.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_6000 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (19819, 1), (14734507, 1), (7669199429424562059773, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP19819
  · exact FacP8.primeP14734507
  · exact FacP24.primeP7669199429424562059773

private theorem hprime_6001 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2853691770551, 1), (25312015113602089219, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP16.primeP2853691770551
  · exact FacP22.primeP25312015113602089219

private theorem hprime_6002 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (3559, 1), (18553, 1), (1082351, 1), (2409916098555755789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3559
  · exact FacP1.primeP18553
  · exact FacP6.primeP1082351
  · exact FacP21.primeP2409916098555755789

private theorem hprime_6003 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (30361646625881, 1), (1208838866535365629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP17.primeP30361646625881
  · exact FacP21.primeP1208838866535365629

private theorem hprime_6004 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (737801, 1), (2500523, 1), (46657399, 1), (26007164394307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP737801
  · exact FacP6.primeP2500523
  · exact FacP9.primeP46657399
  · exact FacP17.primeP26007164394307

private theorem hprime_6005 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (83, 1), (307, 1), (2111, 1), (9433, 1), (13669, 1), (72211, 1), (103947137999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP307
  · exact FacP0.primeP2111
  · exact FacP1.primeP9433
  · exact FacP1.primeP13669
  · exact FacP3.primeP72211
  · exact FacP14.primeP103947137999

private theorem hprime_6006 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (53, 1), (2447, 1), (2789, 1), (98101, 1), (8550568906651640153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP2447
  · exact FacP0.primeP2789
  · exact FacP3.primeP98101
  · exact FacP22.primeP8550568906651640153

private theorem hprime_6007 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (167, 1), (11390441, 1), (37955002795158587113687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP8.primeP11390441
  · exact FacP24.primeP37955002795158587113687

private theorem hprime_6008 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (95959, 1), (41867294678911397821171703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP3.primeP95959
  · exact FacP26.primeP41867294678911397821171703

private theorem hprime_6009 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (11871260416770492091670053202291663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP11871260416770492091670053202291663

private theorem hprime_6010 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (733, 1), (3052838579167422441923367682223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP733
  · exact FacP29.primeP3052838579167422441923367682223

private theorem hprime_6011 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (2245277, 1), (6345407, 1), (277736087, 1), (4752073477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP6.primeP2245277
  · exact FacP7.primeP6345407
  · exact FacP10.primeP277736087
  · exact FacP12.primeP4752073477

private theorem hprime_6012 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (232172959, 1), (507245966664677174460809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP10.primeP232172959
  · exact FacP25.primeP507245966664677174460809

private theorem hprime_6013 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (479, 1), (15622019530028168918958556759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP479
  · exact FacP27.primeP15622019530028168918958556759

private theorem hprime_6014 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (665105575481, 1), (3363607663100645613119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP665105575481
  · exact FacP24.primeP3363607663100645613119

private theorem hprime_6015 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (36763513, 1), (289561717, 1), (210150187143422129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP36763513
  · exact FacP10.primeP289561717
  · exact FacP20.primeP210150187143422129

private theorem hprime_6016 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (89, 1), (49433, 1), (15513977, 1), (1130170135278219829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP2.primeP49433
  · exact FacP8.primeP15513977
  · exact FacP21.primeP1130170135278219829

private theorem hprime_6017 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (277, 1), (63696834772309903202978384513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP277
  · exact FacP28.primeP63696834772309903202978384513

private theorem hprime_6018 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (907, 1), (86287, 1), (796924652621, 1), (35862954874051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP907
  · exact FacP3.primeP86287
  · exact FacP15.primeP796924652621
  · exact FacP17.primeP35862954874051

private theorem hprime_6019 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2236618985173876765453238982650309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2236618985173876765453238982650309

private theorem hprime_6020 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (583291, 1), (3834341089620247921087206979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP583291
  · exact FacP27.primeP3834341089620247921087206979

private theorem hprime_6021 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (449, 1), (1114567, 1), (15439937, 1), (41349659688546647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP6.primeP1114567
  · exact FacP8.primeP15439937
  · exact FacP20.primeP41349659688546647

private theorem hprime_6022 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2235754525746309674454944724332339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2235754525746309674454944724332339

private theorem hprime_6023 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (751, 1), (4090033, 1), (4191136459, 1), (5601339706187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP751
  · exact FacP7.primeP4090033
  · exact FacP12.primeP4191136459
  · exact FacP16.primeP5601339706187

private theorem hprime_6024 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (2977619, 1), (18809057, 1), (175809432309780229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP7.primeP2977619
  · exact FacP8.primeP18809057
  · exact FacP20.primeP175809432309780229

private theorem hprime_6025 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4609513, 1), (484843026456160365215669753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP4609513
  · exact FacP27.primeP484843026456160365215669753

private theorem hprime_6026 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2039, 1), (6121, 1), (46133, 1), (4700071, 1), (117971864968361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2039
  · exact FacP0.primeP6121
  · exact FacP2.primeP46133
  · exact FacP7.primeP4700071
  · exact FacP18.primeP117971864968361

private theorem hprime_6027 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (229, 1), (78250561643227, 1), (3041651194303313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP17.primeP78250561643227
  · exact FacP19.primeP3041651194303313

private theorem hprime_6028 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (691573, 1), (3230949698059261823417770183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP691573
  · exact FacP27.primeP3230949698059261823417770183

private theorem hprime_6029 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (3244273, 1), (22215963144359054168750203, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP7.primeP3244273
  · exact FacP26.primeP22215963144359054168750203

private theorem hprime_6030 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2234272984039685900299274675636939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2234272984039685900299274675636939

private theorem hprime_6031 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (1361, 1), (2058841289, 1), (61318554376569241457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1361
  · exact FacP12.primeP2058841289
  · exact FacP22.primeP61318554376569241457

private theorem hprime_6032 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (22739, 1), (7835363, 1), (115009913079419836043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP1.primeP22739
  · exact FacP7.primeP7835363
  · exact FacP23.primeP115009913079419836043

private theorem hprime_6033 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (2421449, 1), (485954311327, 1), (4227183985967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP6.primeP2421449
  · exact FacP15.primeP485954311327
  · exact FacP16.primeP4227183985967

private theorem hprime_6034 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (83, 1), (111187, 1), (845027, 1), (6466781, 1), (1924888472909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP3.primeP111187
  · exact FacP5.primeP845027
  · exact FacP7.primeP6466781
  · exact FacP16.primeP1924888472909

private theorem hprime_6035 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (2251, 1), (3919, 1), (19467677311477813842778897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2251
  · exact FacP0.primeP3919
  · exact FacP26.primeP19467677311477813842778897

private theorem hprime_6036 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (307, 1), (5351, 1), (194139040796159266763655761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP0.primeP5351
  · exact FacP26.primeP194139040796159266763655761

private theorem hprime_6037 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1567, 1), (11519, 1), (253361, 1), (488023435809696050413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1567
  · exact FacP1.primeP11519
  · exact FacP4.primeP253361
  · exact FacP23.primeP488023435809696050413

private theorem hprime_6038 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (677, 1), (2593, 1), (6262229474308215381518983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP677
  · exact FacP0.primeP2593
  · exact FacP26.primeP6262229474308215381518983

private theorem hprime_6039 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (257, 1), (26880202548752881887983928919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP28.primeP26880202548752881887983928919

private theorem hprime_6040 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2230859078473022104937232916620109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2230859078473022104937232916620109

private theorem hprime_6041 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (8429, 1), (37807157825409897245690989853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8429
  · exact FacP28.primeP37807157825409897245690989853

private theorem hprime_6042 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (650407649, 1), (930003700259, 1), (3687073106749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP650407649
  · exact FacP15.primeP930003700259
  · exact FacP16.primeP3687073106749

private theorem hprime_6043 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (13463959, 1), (165642310428574573761518171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP13463959
  · exact FacP26.primeP165642310428574573761518171

private theorem hprime_6044 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (8050526111843340606030514149007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP29.primeP8050526111843340606030514149007

private theorem hprime_6045 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (23, 1), (251, 1), (35591, 1), (9694885939, 1), (30845355745049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP251
  · exact FacP2.primeP35591
  · exact FacP13.primeP9694885939
  · exact FacP17.primeP30845355745049

private theorem hprime_6046 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (23238565153, 1), (2340123678074657569433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP13.primeP23238565153
  · exact FacP23.primeP2340123678074657569433

private theorem hprime_6047 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (411491, 1), (264919073191, 1), (20451934325522039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP411491
  · exact FacP15.primeP264919073191
  · exact FacP20.primeP20451934325522039

private theorem hprime_6048 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1847, 1), (12611, 1), (319811, 1), (299238913054743722257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1847
  · exact FacP1.primeP12611
  · exact FacP4.primeP319811
  · exact FacP23.primeP299238913054743722257

private theorem hprime_6049 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2129, 1), (270821, 1), (2044673, 1), (1890313845086914727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2129
  · exact FacP4.primeP270821
  · exact FacP6.primeP2044673
  · exact FacP21.primeP1890313845086914727

private theorem hprime_6050 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9859, 1), (226034588395860449668272347651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP9859
  · exact FacP28.primeP226034588395860449668272347651

private theorem hprime_6051 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (26847611176159041433331719186633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP29.primeP26847611176159041433331719186633

private theorem hprime_6052 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (14197, 1), (588773, 1), (38080372593574093200167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP14197
  · exact FacP5.primeP588773
  · exact FacP24.primeP38080372593574093200167

private theorem hprime_6053 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3229, 1), (58453, 1), (11804859910366886982818447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3229
  · exact FacP2.primeP58453
  · exact FacP26.primeP11804859910366886982818447

private theorem hprime_6054 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 3), (53, 1), (228867280157745240141968796421, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP28.primeP228867280157745240141968796421

private theorem hprime_6055 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (26723, 1), (205633, 1), (405386759142285110427851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP26723
  · exact FacP4.primeP205633
  · exact FacP25.primeP405386759142285110427851

private theorem hprime_6056 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (353, 1), (3677, 1), (2312201, 1), (2170321171371739129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP0.primeP353
  · exact FacP0.primeP3677
  · exact FacP6.primeP2312201
  · exact FacP21.primeP2170321171371739129

private theorem hprime_6057 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (318183349889254883195308762145377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP318183349889254883195308762145377

private theorem hprime_6058 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (25667, 1), (189583, 1), (2915206289703825354007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP1.primeP25667
  · exact FacP4.primeP189583
  · exact FacP24.primeP2915206289703825354007

private theorem hprime_6059 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (4547, 1), (10684588903, 1), (405641309721471433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP4547
  · exact FacP13.primeP10684588903
  · exact FacP21.primeP405641309721471433

private theorem hprime_6060 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (3780419781449637762073919025301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP3780419781449637762073919025301

private theorem hprime_6061 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1543, 1), (19862746139, 1), (10376428659844366381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1543
  · exact FacP13.primeP19862746139
  · exact FacP22.primeP10376428659844366381

private theorem hprime_6062 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (503, 1), (5227, 1), (86423, 1), (515584272418221887987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP503
  · exact FacP0.primeP5227
  · exact FacP3.primeP86423
  · exact FacP23.primeP515584272418221887987

private theorem hprime_6063 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (240644479, 1), (40746029851555445354123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP10.primeP240644479
  · exact FacP24.primeP40746029851555445354123

private theorem hprime_6064 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3537929807, 1), (629091483801902860613327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP3537929807
  · exact FacP25.primeP629091483801902860613327

private theorem hprime_6065 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (1244143, 1), (4745077981173579033332449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP6.primeP1244143
  · exact FacP26.primeP4745077981173579033332449

private theorem hprime_6066 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (157, 1), (191, 1), (229, 1), (241, 1), (419, 1), (458442921693592965431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP191
  · exact FacP0.primeP229
  · exact FacP0.primeP241
  · exact FacP0.primeP419
  · exact FacP23.primeP458442921693592965431

private theorem hprime_6067 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 2), (67, 1), (84463, 1), (8190038693, 1), (29221467876571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP3.primeP84463
  · exact FacP13.primeP8190038693
  · exact FacP17.primeP29221467876571

private theorem hprime_6068 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (130886207974824930553777994699867, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP130886207974824930553777994699867

private theorem hprime_6069 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (65579, 1), (242551, 1), (4068012071, 1), (34384337057801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP65579
  · exact FacP4.primeP242551
  · exact FacP12.primeP4068012071
  · exact FacP17.primeP34384337057801

private theorem hprime_6070 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1777, 1), (1251916112586468685597435987607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1777
  · exact FacP28.primeP1251916112586468685597435987607

private theorem hprime_6071 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (149, 1), (10243, 1), (112919, 1), (293795473207575130333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP1.primeP10243
  · exact FacP3.primeP112919
  · exact FacP23.primeP293795473207575130333

private theorem hprime_6072 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (167, 1), (6871, 1), (241973, 1), (1144493141668167066857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP6871
  · exact FacP4.primeP241973
  · exact FacP23.primeP1144493141668167066857

private theorem hprime_6073 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2224080150811375465094972369573659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2224080150811375465094972369573659

private theorem hprime_6074 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (9391, 1), (13907, 1), (6988036138037506830602689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP9391
  · exact FacP1.primeP13907
  · exact FacP26.primeP6988036138037506830602689

private theorem hprime_6075 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1223, 1), (81632713, 1), (4314442169, 1), (5162248331269, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1223
  · exact FacP9.primeP81632713
  · exact FacP12.primeP4314442169
  · exact FacP16.primeP5162248331269

private theorem hprime_6076 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (167, 1), (164321, 1), (184136339243, 1), (19129569291643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP4.primeP164321
  · exact FacP14.primeP184136339243
  · exact FacP17.primeP19129569291643

private theorem hprime_6077 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1307, 1), (118973, 1), (15119208463, 1), (945577098217313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1307
  · exact FacP3.primeP118973
  · exact FacP13.primeP15119208463
  · exact FacP18.primeP945577098217313

private theorem hprime_6078 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (17, 1), (53, 1), (467, 1), (129917, 1), (23684312691827201660033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP3.primeP129917
  · exact FacP24.primeP23684312691827201660033

private theorem hprime_6079 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (329436949, 1), (4206255979, 1), (1604197884832229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP329436949
  · exact FacP12.primeP4206255979
  · exact FacP19.primeP1604197884832229

private theorem hprime_6080 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (61, 1), (143791, 1), (623469473890907438822897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP3.primeP143791
  · exact FacP25.primeP623469473890907438822897

private theorem hprime_6081 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (138547, 1), (948659, 1), (14157575371, 1), (1194553897783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP138547
  · exact FacP5.primeP948659
  · exact FacP13.primeP14157575371
  · exact FacP15.primeP1194553897783

private theorem hprime_6082 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2222315215572215209874454529105709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2222315215572215209874454529105709

private theorem hprime_6083 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (15078319, 1), (826504139, 1), (885190802429309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP15078319
  · exact FacP11.primeP826504139
  · exact FacP18.primeP885190802429309

private theorem hprime_6084 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (28859, 1), (63920745407, 1), (172085553014112649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP28859
  · exact FacP14.primeP63920745407
  · exact FacP20.primeP172085553014112649

private theorem hprime_6085 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (499, 1), (184680581, 1), (480025639, 1), (50217957029549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP499
  · exact FacP10.primeP184680581
  · exact FacP11.primeP480025639
  · exact FacP17.primeP50217957029549

private theorem hprime_6086 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (746267, 1), (7386214330767311978530439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP5.primeP746267
  · exact FacP26.primeP7386214330767311978530439

private theorem hprime_6087 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (107, 1), (349, 1), (368395537879, 1), (7020398521794419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP349
  · exact FacP15.primeP368395537879
  · exact FacP19.primeP7020398521794419

private theorem hprime_6088 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (18776221, 1), (20669107, 1), (5722938682224741547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP18776221
  · exact FacP8.primeP20669107
  · exact FacP22.primeP5722938682224741547

private theorem hprime_6089 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (587, 1), (11867, 1), (45547431249527220104412413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP587
  · exact FacP1.primeP11867
  · exact FacP26.primeP45547431249527220104412413

private theorem hprime_6090 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (13791222991690152900828398356919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP13791222991690152900828398356919

private theorem hprime_6091 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (109, 1), (263, 1), (4019, 1), (421783, 1), (210534578591418863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP263
  · exact FacP0.primeP4019
  · exact FacP5.primeP421783
  · exact FacP20.primeP210534578591418863

private theorem hprime_6092 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (4007, 1), (39569, 1), (1076937581423115493106371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4007
  · exact FacP2.primeP39569
  · exact FacP25.primeP1076937581423115493106371

private theorem hprime_6093 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (114167, 1), (29329364371, 1), (2309590682239471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP3.primeP114167
  · exact FacP13.primeP29329364371
  · exact FacP19.primeP2309590682239471

private theorem hprime_6094 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (7537, 1), (92381, 1), (4590275005841137252207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP0.primeP7537
  · exact FacP3.primeP92381
  · exact FacP24.primeP4590275005841137252207

private theorem hprime_6095 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2218910461323811963984471228856239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2218910461323811963984471228856239

private theorem hprime_6096 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (3517, 1), (9803, 1), (6502231341801133796363887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3517
  · exact FacP1.primeP9803
  · exact FacP26.primeP6502231341801133796363887

private theorem hprime_6097 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (431, 1), (11867, 1), (172589, 1), (467557, 1), (8058752060077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP1.primeP11867
  · exact FacP4.primeP172589
  · exact FacP5.primeP467557
  · exact FacP16.primeP8058752060077

private theorem hprime_6098 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (63977, 1), (517512338920016635494880571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP2.primeP63977
  · exact FacP27.primeP517512338920016635494880571

private theorem hprime_6099 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4139, 1), (104629241, 1), (294979499, 1), (17361960977989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4139
  · exact FacP9.primeP104629241
  · exact FacP10.primeP294979499
  · exact FacP17.primeP17361960977989

private theorem hprime_6100 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (143276423, 1), (315901904988406265944967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP143276423
  · exact FacP25.primeP315901904988406265944967

private theorem hprime_6101 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (4507, 1), (82561, 1), (26237117, 1), (1189155970462231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP4507
  · exact FacP3.primeP82561
  · exact FacP8.primeP26237117
  · exact FacP19.primeP1189155970462231

private theorem hprime_6102 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (479, 1), (5177807, 1), (1622533776786257152703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP479
  · exact FacP7.primeP5177807
  · exact FacP23.primeP1622533776786257152703

private theorem hprime_6103 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (30109, 1), (6228047303, 1), (11824164257640160957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP30109
  · exact FacP12.primeP6228047303
  · exact FacP22.primeP11824164257640160957

private theorem hprime_6104 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (66403, 1), (28091561, 1), (40978944392573700137, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP3.primeP66403
  · exact FacP8.primeP28091561
  · exact FacP22.primeP40978944392573700137

private theorem hprime_6105 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8831, 1), (1364569, 1), (7719915029, 1), (23824959059519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8831
  · exact FacP6.primeP1364569
  · exact FacP12.primeP7719915029
  · exact FacP17.primeP23824959059519

private theorem hprime_6106 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (587, 1), (96461, 1), (117732053, 1), (332449235137491809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP587
  · exact FacP3.primeP96461
  · exact FacP10.primeP117732053
  · exact FacP21.primeP332449235137491809

private theorem hprime_6107 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (149, 1), (362770330522761149663156224901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP28.primeP362770330522761149663156224901

private theorem hprime_6108 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (25301, 1), (413263, 1), (7306800332424981125707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP25301
  · exact FacP5.primeP413263
  · exact FacP24.primeP7306800332424981125707

private theorem hprime_6109 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (719, 1), (1393043, 1), (14054123449, 1), (157357646894423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP719
  · exact FacP6.primeP1393043
  · exact FacP13.primeP14054123449
  · exact FacP18.primeP157357646894423

private theorem hprime_6110 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (449, 1), (19972189099774163406021826313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP27.primeP19972189099774163406021826313

private theorem hprime_6111 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (227, 1), (96220329479, 1), (7798812529840985021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP14.primeP96220329479
  · exact FacP22.primeP7798812529840985021

private theorem hprime_6112 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (109, 1), (496353376481687292792426127199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP28.primeP496353376481687292792426127199

private theorem hprime_6113 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2777, 1), (5264821, 1), (151440057900188886771377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2777
  · exact FacP7.primeP5264821
  · exact FacP25.primeP151440057900188886771377

private theorem hprime_6114 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3133149416078569, 1), (706634841151710631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP3133149416078569
  · exact FacP21.primeP706634841151710631

private theorem hprime_6115 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (2237, 1), (1015592455607, 1), (4573445778021521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP2237
  · exact FacP15.primeP1015592455607
  · exact FacP19.primeP4573445778021521

private theorem hprime_6116 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (839, 1), (1493, 1), (1766956347991245909591197957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP839
  · exact FacP0.primeP1493
  · exact FacP27.primeP1766956347991245909591197957

private theorem hprime_6117 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (29, 1), (53, 1), (641325519957208580709420852659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP28.primeP641325519957208580709420852659

private theorem hprime_6118 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (13334472058027, 1), (165952333913134280467, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP13334472058027
  · exact FacP23.primeP165952333913134280467

private theorem hprime_6119 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (70444510015157, 1), (31410864568788591877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP70444510015157
  · exact FacP22.primeP31410864568788591877

private theorem hprime_6120 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (13723, 1), (8004088800293, 1), (128292754858283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP1.primeP13723
  · exact FacP16.primeP8004088800293
  · exact FacP18.primeP128292754858283

private theorem hprime_6121 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (20707, 1), (324847, 1), (328883880486923869968871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP20707
  · exact FacP4.primeP324847
  · exact FacP25.primeP328883880486923869968871

private theorem hprime_6122 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (7753, 1), (7927, 1), (21347, 1), (42923, 1), (913550298817943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP7753
  · exact FacP0.primeP7927
  · exact FacP1.primeP21347
  · exact FacP2.primeP42923
  · exact FacP18.primeP913550298817943

private theorem hprime_6123 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (14759, 1), (2360159098267, 1), (63501524710988953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP14759
  · exact FacP16.primeP2360159098267
  · exact FacP20.primeP63501524710988953

private theorem hprime_6124 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1979, 1), (58824582725479496893546175959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP1979
  · exact FacP28.primeP58824582725479496893546175959

private theorem hprime_6125 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 2), (53, 1), (89, 1), (5791, 1), (6736885547520667793367593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP5791
  · exact FacP26.primeP6736885547520667793367593

private theorem hprime_6126 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2211535625244313151674874013270439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2211535625244313151674874013270439

private theorem hprime_6127 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (41, 1), (53, 1), (1962451, 1), (280567691, 1), (5761615692785707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP6.primeP1962451
  · exact FacP10.primeP280567691
  · exact FacP19.primeP5761615692785707

private theorem hprime_6128 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (1049, 1), (2664534653672844101812562671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP1049
  · exact FacP27.primeP2664534653672844101812562671

private theorem hprime_6129 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (52861824147414228295132727130617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP29.primeP52861824147414228295132727130617

private theorem hprime_6130 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1217963, 1), (9258121879, 1), (11531105508692701, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP6.primeP1217963
  · exact FacP13.primeP9258121879
  · exact FacP19.primeP11531105508692701

private theorem hprime_6131 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (51621763, 1), (86637202747, 1), (15941222310749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP9.primeP51621763
  · exact FacP14.primeP86637202747
  · exact FacP17.primeP15941222310749

private theorem hprime_6132 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (3319, 1), (4703, 1), (4444331, 1), (347353583, 1), (414656617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP3319
  · exact FacP0.primeP4703
  · exact FacP7.primeP4444331
  · exact FacP10.primeP347353583
  · exact FacP11.primeP414656617

private theorem hprime_6133 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (55695021181, 1), (150829953336328848353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP14.primeP55695021181
  · exact FacP23.primeP150829953336328848353

private theorem hprime_6134 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2089, 1), (152213, 1), (389047, 1), (17859093831601762291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2089
  · exact FacP3.primeP152213
  · exact FacP4.primeP389047
  · exact FacP22.primeP17859093831601762291

private theorem hprime_6135 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 2), (7583, 1), (42283015740755562004084997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP7583
  · exact FacP26.primeP42283015740755562004084997

private theorem hprime_6136 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (1474769, 1), (22353228641711802462526583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP6.primeP1474769
  · exact FacP26.primeP22353228641711802462526583

private theorem hprime_6137 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (711089, 1), (3105694914987330452068480351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP711089
  · exact FacP27.primeP3105694914987330452068480351

private theorem hprime_6138 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (20637196707738964578368395581337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP29.primeP20637196707738964578368395581337

private theorem hprime_6139 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (131, 1), (337, 1), (1709, 1), (56835221, 1), (5658588867132613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP337
  · exact FacP0.primeP1709
  · exact FacP9.primeP56835221
  · exact FacP19.primeP5658588867132613

private theorem hprime_6140 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 2), (53, 2), (89, 1), (157, 1), (1123, 1), (3156609001685542913267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP157
  · exact FacP0.primeP1123
  · exact FacP24.primeP3156609001685542913267

private theorem hprime_6141 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (4481, 1), (8231921501, 1), (6874986545083861231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP4481
  · exact FacP13.primeP8231921501
  · exact FacP22.primeP6874986545083861231

private theorem hprime_6142 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (71213141898820475665430935597369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP71213141898820475665430935597369

private theorem hprime_6143 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (9913740983749, 1), (31809884621942140963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP9913740983749
  · exact FacP22.primeP31809884621942140963

private theorem hprime_6144 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (1123, 1), (14983, 1), (18725707801, 1), (20784056629423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP0.primeP1123
  · exact FacP1.primeP14983
  · exact FacP13.primeP18725707801
  · exact FacP17.primeP20784056629423

private theorem hprime_6145 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (383, 1), (282991, 1), (20360172585071156494299653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP4.primeP282991
  · exact FacP26.primeP20360172585071156494299653

private theorem hprime_6146 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (5441958469, 1), (1997457041851057494977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP12.primeP5441958469
  · exact FacP23.primeP1997457041851057494977

private theorem hprime_6147 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (797, 1), (1301, 1), (20759, 1), (579079, 1), (13616744895714379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP797
  · exact FacP0.primeP1301
  · exact FacP1.primeP20759
  · exact FacP5.primeP579079
  · exact FacP19.primeP13616744895714379

private theorem hprime_6148 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (23, 1), (53, 1), (151, 1), (23539, 1), (103231, 1), (3458597, 1), (261550493389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP1.primeP23539
  · exact FacP3.primeP103231
  · exact FacP7.primeP3458597
  · exact FacP15.primeP261550493389

private theorem hprime_6149 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (4337, 1), (16408958282535674105762155697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP4337
  · exact FacP27.primeP16408958282535674105762155697

private theorem hprime_6150 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (40841, 1), (6890316071, 1), (71906056994314511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP2.primeP40841
  · exact FacP12.primeP6890316071
  · exact FacP20.primeP71906056994314511

private theorem hprime_6151 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (733, 1), (2528243, 1), (163721911, 1), (30162320352761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP0.primeP733
  · exact FacP6.primeP2528243
  · exact FacP10.primeP163721911
  · exact FacP17.primeP30162320352761

private theorem hprime_6152 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229727867, 1), (6827451419592876980070467, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP229727867
  · exact FacP26.primeP6827451419592876980070467

private theorem hprime_6153 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (571, 1), (113567, 1), (513211954349, 1), (66255464206823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP571
  · exact FacP3.primeP113567
  · exact FacP15.primeP513211954349
  · exact FacP17.primeP66255464206823

private theorem hprime_6154 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (1382750402617, 1), (7855083267402282209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP15.primeP1382750402617
  · exact FacP22.primeP7855083267402282209

private theorem hprime_6155 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (314946092461842648225761806910987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP314946092461842648225761806910987

private theorem hprime_6156 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131436555043, 1), (16770796170082627962463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP131436555043
  · exact FacP24.primeP16770796170082627962463

private theorem hprime_6157 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (24925016981231672318998662997069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP29.primeP24925016981231672318998662997069

private theorem hprime_6158 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (743, 1), (448321, 1), (33586856446118054135549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP743
  · exact FacP5.primeP448321
  · exact FacP24.primeP33586856446118054135549

private theorem hprime_6159 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (43159, 1), (198649823060207492123550343, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP2.primeP43159
  · exact FacP26.primeP198649823060207492123550343

private theorem hprime_6160 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (43, 1), (53, 1), (2696835862289927445905606876317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP29.primeP2696835862289927445905606876317

private theorem hprime_6161 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (1289, 1), (4524139, 1), (23131103, 1), (1256434824690011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1289
  · exact FacP7.primeP4524139
  · exact FacP8.primeP23131103
  · exact FacP19.primeP1256434824690011

private theorem hprime_6162 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (11183509940625186520275544818337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP29.primeP11183509940625186520275544818337

private theorem hprime_6163 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (167, 1), (811, 1), (419651, 1), (615580351, 1), (480589324037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP167
  · exact FacP0.primeP811
  · exact FacP5.primeP419651
  · exact FacP11.primeP615580351
  · exact FacP15.primeP480589324037

private theorem hprime_6164 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (321403, 1), (369092959, 1), (18567177902642618917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP321403
  · exact FacP10.primeP369092959
  · exact FacP22.primeP18567177902642618917

private theorem hprime_6165 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (367, 1), (1621, 1), (58831, 1), (938980261077593869531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP367
  · exact FacP0.primeP1621
  · exact FacP2.primeP58831
  · exact FacP23.primeP938980261077593869531

private theorem hprime_6166 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (14569068404971, 1), (107640000760804395329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP14569068404971
  · exact FacP23.primeP107640000760804395329

private theorem hprime_6167 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (883, 1), (2492900881593041090214245073973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP883
  · exact FacP28.primeP2492900881593041090214245073973

private theorem hprime_6168 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (275885993, 1), (7977735917930629995710113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP275885993
  · exact FacP26.primeP7977735917930629995710113

private theorem hprime_6169 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (46102841, 1), (47735483480304454794608399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP46102841
  · exact FacP26.primeP47735483480304454794608399

private theorem hprime_6170 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (151, 1), (142211, 1), (244547, 1), (32227323193710528509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP3.primeP142211
  · exact FacP4.primeP244547
  · exact FacP22.primeP32227323193710528509

private theorem hprime_6171 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (396773297, 1), (29248610129, 1), (189562353914053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP396773297
  · exact FacP13.primeP29248610129
  · exact FacP18.primeP189562353914053

private theorem hprime_6172 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (1822621340201, 1), (4294776493990232639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP16.primeP1822621340201
  · exact FacP22.primeP4294776493990232639

private theorem hprime_6173 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (887, 1), (195971, 1), (436328709780397851903323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP887
  · exact FacP4.primeP195971
  · exact FacP25.primeP436328709780397851903323

private theorem hprime_6174 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (41947, 1), (1278846060773506738901998367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP2.primeP41947
  · exact FacP27.primeP1278846060773506738901998367

private theorem hprime_6175 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (13, 1), (23, 2), (43, 1), (103, 1), (187187138022575085905317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP103
  · exact FacP25.primeP187187138022575085905317

private theorem hprime_6176 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (1049, 1), (2156408257, 1), (14509930258919606389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP1049
  · exact FacP12.primeP2156408257
  · exact FacP22.primeP14509930258919606389

private theorem hprime_6177 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (20201, 1), (108849230004504944273122115539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP20201
  · exact FacP28.primeP108849230004504944273122115539

private theorem hprime_6178 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (83, 1), (1394203678680008365519412454257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP28.primeP1394203678680008365519412454257

private theorem hprime_6179 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (3301, 1), (5597026578669859339302777781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP3301
  · exact FacP27.primeP5597026578669859339302777781

private theorem hprime_6180 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1381, 1), (10830091099, 1), (14977313191382858473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1381
  · exact FacP13.primeP10830091099
  · exact FacP22.primeP14977313191382858473

private theorem hprime_6181 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (2097475429524239, 1), (7034258546716169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP19.primeP2097475429524239
  · exact FacP19.primeP7034258546716169

private theorem hprime_6182 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3440634077869, 1), (638920561187144814811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP3440634077869
  · exact FacP23.primeP638920561187144814811

private theorem hprime_6183 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (67, 1), (83, 1), (281, 1), (491, 1), (911, 1), (64169012741199645401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP83
  · exact FacP0.primeP281
  · exact FacP0.primeP491
  · exact FacP0.primeP911
  · exact FacP22.primeP64169012741199645401

private theorem hprime_6184 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4507, 1), (4673686159, 1), (104318380510076047703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4507
  · exact FacP12.primeP4673686159
  · exact FacP23.primeP104318380510076047703

private theorem hprime_6185 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (7157483, 1), (44587973, 1), (222097666970889821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP7.primeP7157483
  · exact FacP9.primeP44587973
  · exact FacP20.primeP222097666970889821

private theorem hprime_6186 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (3353113, 1), (93609814597952271789906079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3353113
  · exact FacP26.primeP93609814597952271789906079

private theorem hprime_6187 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (195329, 1), (11247826948061372977894805641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP195329
  · exact FacP27.primeP11247826948061372977894805641

private theorem hprime_6188 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6199, 1), (775002637, 1), (457216410365761595953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6199
  · exact FacP11.primeP775002637
  · exact FacP23.primeP457216410365761595953

private theorem hprime_6189 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (958339, 1), (2291940105942616226881221631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP958339
  · exact FacP27.primeP2291940105942616226881221631

private theorem hprime_6190 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (83233, 1), (10617251, 1), (9450417136376461991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP3.primeP83233
  · exact FacP8.primeP10617251
  · exact FacP22.primeP9450417136376461991

private theorem hprime_6191 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (197, 1), (277, 1), (51461, 1), (26965185156990621768749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP277
  · exact FacP2.primeP51461
  · exact FacP24.primeP26965185156990621768749

private theorem hprime_6192 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (355646479674047, 1), (31989053560138679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP18.primeP355646479674047
  · exact FacP20.primeP31989053560138679

private theorem hprime_6193 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (66656207, 1), (1733607366474300965091733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP9.primeP66656207
  · exact FacP25.primeP1733607366474300965091733

private theorem hprime_6194 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (206243771, 1), (818789636776320796224283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP206243771
  · exact FacP25.primeP818789636776320796224283

private theorem hprime_6195 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1789, 1), (34939, 1), (1132769124943660867704539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1789
  · exact FacP2.primeP34939
  · exact FacP25.primeP1132769124943660867704539

private theorem hprime_6196 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (16181132699, 1), (2559262956709211323547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP16181132699
  · exact FacP23.primeP2559262956709211323547

private theorem hprime_6197 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (5297, 1), (12409, 1), (123417461, 1), (27608925290437529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5297
  · exact FacP1.primeP12409
  · exact FacP10.primeP123417461
  · exact FacP20.primeP27608925290437529

private theorem hprime_6198 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11628009078193, 1), (188732163420077049473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP11628009078193
  · exact FacP23.primeP188732163420077049473

private theorem hprime_6199 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (3407, 1), (16057, 1), (5730180169426663068415573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3407
  · exact FacP1.primeP16057
  · exact FacP26.primeP5730180169426663068415573

private theorem hprime_6200 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (8233, 1), (1206291781, 1), (625860171699158831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP0.primeP8233
  · exact FacP11.primeP1206291781
  · exact FacP21.primeP625860171699158831

private theorem hprime_6201 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (521, 1), (9001, 1), (210943, 1), (24912045493611384727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP521
  · exact FacP0.primeP9001
  · exact FacP4.primeP210943
  · exact FacP22.primeP24912045493611384727

private theorem hprime_6202 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (90071, 1), (155090124063710780100410537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP3.primeP90071
  · exact FacP26.primeP155090124063710780100410537

private theorem hprime_6203 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (63928159, 1), (34303962653130859230781301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP63928159
  · exact FacP26.primeP34303962653130859230781301

private theorem hprime_6204 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (257, 1), (309193, 1), (3942389468377292560062377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP4.primeP309193
  · exact FacP25.primeP3942389468377292560062377

private theorem hprime_6205 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (6623990285770258275928819210519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP29.primeP6623990285770258275928819210519

private theorem hprime_6206 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (191, 1), (48752707, 1), (13849508494424470553321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP9.primeP48752707
  · exact FacP24.primeP13849508494424470553321

private theorem hprime_6207 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (2081, 1), (8597, 1), (232109, 1), (37759511, 1), (607868764931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP2081
  · exact FacP0.primeP8597
  · exact FacP4.primeP232109
  · exact FacP9.primeP37759511
  · exact FacP15.primeP607868764931

private theorem hprime_6208 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (557, 1), (1603793, 1), (188764393545139895301953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP6.primeP1603793
  · exact FacP25.primeP188764393545139895301953

private theorem hprime_6209 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (53, 1), (6389989485276557631872708759513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP6389989485276557631872708759513

private theorem hprime_6210 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (83, 1), (91249, 1), (4320865273, 1), (3562919380184123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP3.primeP91249
  · exact FacP12.primeP4320865273
  · exact FacP19.primeP3562919380184123

private theorem hprime_6211 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (84263, 1), (1167473, 1), (692822556069655711207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP3.primeP84263
  · exact FacP6.primeP1167473
  · exact FacP23.primeP692822556069655711207

private theorem hprime_6212 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (43, 1), (53, 1), (661, 1), (44729, 1), (42034504801977254254397, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP661
  · exact FacP2.primeP44729
  · exact FacP24.primeP42034504801977254254397

private theorem hprime_6213 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (487, 1), (4013, 1), (392065601, 1), (2859246848180336539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP487
  · exact FacP0.primeP4013
  · exact FacP10.primeP392065601
  · exact FacP21.primeP2859246848180336539

private theorem hprime_6214 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (168503380698527949494275836944543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP168503380698527949494275836944543

private theorem hprime_6215 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (53, 1), (4813, 1), (24413, 1), (47674893773112290075641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP4813
  · exact FacP1.primeP24413
  · exact FacP24.primeP47674893773112290075641

private theorem hprime_6216 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (19749887, 1), (891784455511225898496613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP8.primeP19749887
  · exact FacP25.primeP891784455511225898496613

private theorem hprime_6217 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2870818427051, 1), (762541501873822942559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP2870818427051
  · exact FacP23.primeP762541501873822942559

private theorem hprime_6218 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4591, 1), (1896887, 1), (163620575947, 1), (1536237279341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4591
  · exact FacP6.primeP1896887
  · exact FacP14.primeP163620575947
  · exact FacP15.primeP1536237279341

private theorem hprime_6219 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (157, 1), (733687142933833996598873101973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP28.primeP733687142933833996598873101973

private theorem hprime_6220 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (659, 1), (2455729, 1), (45645553, 1), (29621214169669273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP659
  · exact FacP6.primeP2455729
  · exact FacP9.primeP45645553
  · exact FacP20.primeP29621214169669273

private theorem hprime_6221 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (128681017, 1), (17003429842682070387702367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP128681017
  · exact FacP26.primeP17003429842682070387702367

private theorem hprime_6222 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (191, 1), (278948407, 1), (482268877073138546527, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP191
  · exact FacP10.primeP278948407
  · exact FacP23.primeP482268877073138546527

private theorem hprime_6223 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (8623, 1), (198959, 1), (7919505992549278132517, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP8623
  · exact FacP4.primeP198959
  · exact FacP24.primeP7919505992549278132517

private theorem hprime_6224 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1900711, 1), (405163981, 1), (149470850241229591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP6.primeP1900711
  · exact FacP10.primeP405163981
  · exact FacP20.primeP149470850241229591

private theorem hprime_6225 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (367, 1), (10267, 1), (23719, 1), (24469138868798219020949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP1.primeP10267
  · exact FacP1.primeP23719
  · exact FacP24.primeP24469138868798219020949

private theorem hprime_6226 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (381347, 1), (254531311, 1), (979423737604123549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP4.primeP381347
  · exact FacP10.primeP254531311
  · exact FacP21.primeP979423737604123549

private theorem hprime_6227 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1520324207689867850569961913982459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1520324207689867850569961913982459

private theorem hprime_6228 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (379, 1), (433123, 1), (700969878774477406492883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP5.primeP433123
  · exact FacP25.primeP700969878774477406492883

private theorem hprime_6229 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (383, 1), (297379234646971, 1), (362161232825341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP18.primeP297379234646971
  · exact FacP18.primeP362161232825341

private theorem hprime_6230 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (31, 1), (53, 1), (3571, 1), (53713301, 1), (1559651559703497061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP3571
  · exact FacP9.primeP53713301
  · exact FacP21.primeP1559651559703497061

private theorem hprime_6231 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (569, 1), (5601137651, 1), (685844968966087724881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP569
  · exact FacP12.primeP5601137651
  · exact FacP23.primeP685844968966087724881

private theorem hprime_6232 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2551, 1), (23605243, 1), (36294342188598646758713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2551
  · exact FacP8.primeP23605243
  · exact FacP24.primeP36294342188598646758713

private theorem hprime_6233 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1091, 1), (6143, 1), (129971, 1), (3751444777, 1), (668780064409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1091
  · exact FacP0.primeP6143
  · exact FacP3.primeP129971
  · exact FacP12.primeP3751444777
  · exact FacP15.primeP668780064409

private theorem hprime_6234 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (113, 1), (10139, 1), (46359626177, 1), (1418750210410189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP1.primeP10139
  · exact FacP14.primeP46359626177
  · exact FacP19.primeP1418750210410189

private theorem hprime_6235 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2184965787435629658142280737450489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2184965787435629658142280737450489

private theorem hprime_6236 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (347, 1), (5233, 1), (5711, 1), (330749, 1), (91001301513037033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP0.primeP5233
  · exact FacP0.primeP5711
  · exact FacP4.primeP330749
  · exact FacP20.primeP91001301513037033

private theorem hprime_6237 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (370957633, 1), (195819510433, 1), (970238292901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP10.primeP370957633
  · exact FacP14.primeP195819510433
  · exact FacP15.primeP970238292901

private theorem hprime_6238 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (29317978141, 1), (390125612411179211669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP13.primeP29317978141
  · exact FacP23.primeP390125612411179211669

private theorem hprime_6239 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (35759, 1), (66809, 1), (21139051463, 1), (43254735440503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP35759
  · exact FacP3.primeP66809
  · exact FacP13.primeP21139051463
  · exact FacP17.primeP43254735440503

private theorem hprime_6240 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (983, 1), (214129, 1), (36158666978748980338171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP983
  · exact FacP4.primeP214129
  · exact FacP24.primeP36158666978748980338171

private theorem hprime_6241 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3037, 1), (6981671, 1), (14292917759, 1), (7206517484773, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3037
  · exact FacP7.primeP6981671
  · exact FacP13.primeP14292917759
  · exact FacP16.primeP7206517484773

private theorem hprime_6242 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (161172019877623, 1), (13549663285814097383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP161172019877623
  · exact FacP22.primeP13549663285814097383

private theorem hprime_6243 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (677, 1), (7457, 1), (291043, 1), (64619585133991568309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP677
  · exact FacP0.primeP7457
  · exact FacP4.primeP291043
  · exact FacP22.primeP64619585133991568309

private theorem hprime_6244 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (15204297545083, 1), (4952372951701524737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP17.primeP15204297545083
  · exact FacP22.primeP4952372951701524737

private theorem hprime_6245 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (948407, 1), (175871497, 1), (9395279743458945221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP948407
  · exact FacP10.primeP175871497
  · exact FacP22.primeP9395279743458945221

private theorem hprime_6246 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (715300259, 1), (105235402300573035081449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP11.primeP715300259
  · exact FacP24.primeP105235402300573035081449

private theorem hprime_6247 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (23677, 1), (7090965827177130067264008509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP23677
  · exact FacP27.primeP7090965827177130067264008509

private theorem hprime_6248 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1871, 1), (3253, 1), (18427, 1), (19459812671412914450959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1871
  · exact FacP0.primeP3253
  · exact FacP1.primeP18427
  · exact FacP24.primeP19459812671412914450959

private theorem hprime_6249 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (89, 1), (397, 1), (8931353, 1), (1251427439, 1), (290855924651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP397
  · exact FacP8.primeP8931353
  · exact FacP11.primeP1251427439
  · exact FacP15.primeP290855924651

private theorem hprime_6250 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (167, 1), (336773, 1), (902377974299021545011493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP4.primeP336773
  · exact FacP25.primeP902377974299021545011493

private theorem hprime_6251 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (25463, 1), (15144409245863, 1), (5658801927707431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP25463
  · exact FacP17.primeP15144409245863
  · exact FacP19.primeP5658801927707431

private theorem hprime_6252 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (55259, 1), (2264053601, 1), (2272955239, 1), (7672859239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP55259
  · exact FacP12.primeP2264053601
  · exact FacP12.primeP2272955239
  · exact FacP12.primeP7672859239

private theorem hprime_6253 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (5281, 1), (60457, 1), (82331231748840631558249, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP5281
  · exact FacP2.primeP60457
  · exact FacP24.primeP82331231748840631558249

private theorem hprime_6254 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2099, 1), (697009, 1), (51411409663817195959181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP2099
  · exact FacP5.primeP697009
  · exact FacP24.primeP51411409663817195959181

private theorem hprime_6255 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1083769415011, 1), (2012589739266028497469, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP1083769415011
  · exact FacP23.primeP2012589739266028497469

private theorem hprime_6256 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2180898626440349619778469980361489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2180898626440349619778469980361489

private theorem hprime_6257 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2180329526254836933617518780918789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2180329526254836933617518780918789

private theorem hprime_6258 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (36399175955610073, 1), (59899402166197043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP20.primeP36399175955610073
  · exact FacP20.primeP59899402166197043

private theorem hprime_6259 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (197, 1), (311, 1), (1066889, 1), (1281407, 1), (1530943988365837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP311
  · exact FacP6.primeP1066889
  · exact FacP6.primeP1281407
  · exact FacP19.primeP1530943988365837

private theorem hprime_6260 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (313933, 1), (116074600794449496115913281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP4.primeP313933
  · exact FacP26.primeP116074600794449496115913281

private theorem hprime_6261 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (6949639, 1), (5917831096313036114885717, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP6949639
  · exact FacP26.primeP5917831096313036114885717

private theorem hprime_6262 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2393, 1), (5089729, 1), (5186303, 1), (34502999370606229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2393
  · exact FacP7.primeP5089729
  · exact FacP7.primeP5186303
  · exact FacP20.primeP34502999370606229

private theorem hprime_6263 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (227, 1), (28081, 1), (906910059322902717727691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP1.primeP28081
  · exact FacP25.primeP906910059322902717727691

private theorem hprime_6264 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1566870390990284161090031407509989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1566870390990284161090031407509989

private theorem hprime_6265 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (459937, 1), (9991123, 1), (3985142811409345211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP5.primeP459937
  · exact FacP8.primeP9991123
  · exact FacP21.primeP3985142811409345211

private theorem hprime_6266 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (197, 1), (331, 1), (8867, 1), (23909, 1), (236219, 1), (29013231735907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP331
  · exact FacP0.primeP8867
  · exact FacP1.primeP23909
  · exact FacP4.primeP236219
  · exact FacP17.primeP29013231735907

private theorem hprime_6267 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2178744567320356991597120532119359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2178744567320356991597120532119359

private theorem hprime_6268 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7088047, 1), (271155347, 1), (1133583344493228121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP7088047
  · exact FacP10.primeP271155347
  · exact FacP21.primeP1133583344493228121

private theorem hprime_6269 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (44313806947, 1), (257381419055580457357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP14.primeP44313806947
  · exact FacP23.primeP257381419055580457357

private theorem hprime_6270 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (449, 1), (156501060451289349620535549061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP28.primeP156501060451289349620535549061

private theorem hprime_6271 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (479, 1), (4547424584008734200349648311971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP479
  · exact FacP29.primeP4547424584008734200349648311971

private theorem hprime_6272 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (497705034412919, 1), (625182256232809183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP497705034412919
  · exact FacP21.primeP625182256232809183

private theorem hprime_6273 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (1338222887, 1), (6360646939, 1), (1157726823563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP11.primeP1338222887
  · exact FacP12.primeP6360646939
  · exact FacP15.primeP1157726823563

private theorem hprime_6274 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2938880774299, 1), (25551937887605195179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP16.primeP2938880774299
  · exact FacP22.primeP25551937887605195179

private theorem hprime_6275 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (3313, 1), (627927557, 1), (24336977571740484653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP3313
  · exact FacP11.primeP627927557
  · exact FacP22.primeP24336977571740484653

private theorem hprime_6276 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1283, 1), (28275077, 1), (60007179270425759592029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1283
  · exact FacP8.primeP28275077
  · exact FacP24.primeP60007179270425759592029

private theorem hprime_6277 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (167, 1), (18223, 1), (4152311, 1), (437850067, 1), (56200925731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP1.primeP18223
  · exact FacP7.primeP4152311
  · exact FacP11.primeP437850067
  · exact FacP14.primeP56200925731

private theorem hprime_6278 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1307, 1), (720439, 1), (2311468258708646631343933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1307
  · exact FacP5.primeP720439
  · exact FacP25.primeP2311468258708646631343933

private theorem hprime_6279 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (349, 1), (47601813124990795089102061361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP349
  · exact FacP28.primeP47601813124990795089102061361

private theorem hprime_6280 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (7096841287, 1), (12004374803, 1), (105986343839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP12.primeP7096841287
  · exact FacP13.primeP12004374803
  · exact FacP14.primeP105986343839

private theorem hprime_6281 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (61, 1), (2743015090026070315212483315073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP29.primeP2743015090026070315212483315073

private theorem hprime_6282 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (151, 2), (11827, 1), (163601, 1), (7042717393045433081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP1.primeP11827
  · exact FacP4.primeP163601
  · exact FacP22.primeP7042717393045433081

private theorem hprime_6283 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (162642444480541, 1), (1376019952006584607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP162642444480541
  · exact FacP21.primeP1376019952006584607

private theorem hprime_6284 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (19, 1), (53, 1), (189516001, 1), (6636744875023091252471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP10.primeP189516001
  · exact FacP24.primeP6636744875023091252471

private theorem hprime_6285 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (37277, 1), (2011220836246425885387105383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP2.primeP37277
  · exact FacP27.primeP2011220836246425885387105383

private theorem hprime_6286 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1566560285936954834105199128795339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1566560285936954834105199128795339

private theorem hprime_6287 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (96851969, 1), (3472018763669, 1), (6464624860819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP96851969
  · exact FacP16.primeP3472018763669
  · exact FacP16.primeP6464624860819

private theorem hprime_6288 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (743, 1), (2925638796173621447417440596263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP743
  · exact FacP29.primeP2925638796173621447417440596263

private theorem hprime_6289 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (3761, 1), (348750881, 1), (1587164147, 1), (3768914441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP3761
  · exact FacP10.primeP348750881
  · exact FacP11.primeP1587164147
  · exact FacP12.primeP3768914441

private theorem hprime_6290 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 2), (5857850730635995649098948844579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP5857850730635995649098948844579

private theorem hprime_6291 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (253146480401, 1), (128131940830052000917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP14.primeP253146480401
  · exact FacP23.primeP128131940830052000917

private theorem hprime_6292 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (971, 1), (1951, 1), (1836091, 1), (327226181, 1), (1908956995579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP971
  · exact FacP0.primeP1951
  · exact FacP6.primeP1836091
  · exact FacP10.primeP327226181
  · exact FacP16.primeP1908956995579

private theorem hprime_6293 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (311, 1), (743, 1), (65123, 1), (142494887, 1), (44050973086871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP0.primeP743
  · exact FacP2.primeP65123
  · exact FacP10.primeP142494887
  · exact FacP17.primeP44050973086871

private theorem hprime_6294 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (14464057, 1), (4844596692144047113729577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP8.primeP14464057
  · exact FacP26.primeP4844596692144047113729577

private theorem hprime_6295 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (28687, 1), (89021, 1), (791419, 1), (5454993681356419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP2.primeP28687
  · exact FacP3.primeP89021
  · exact FacP5.primeP791419
  · exact FacP19.primeP5454993681356419

private theorem hprime_6296 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (50507021743101146805938625047923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP29.primeP50507021743101146805938625047923

private theorem hprime_6297 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (83, 1), (14293, 1), (107680573110781369871578583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP1.primeP14293
  · exact FacP26.primeP107680573110781369871578583

private theorem hprime_6298 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (89, 1), (113, 1), (48995299, 1), (629579586347403728089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP113
  · exact FacP9.primeP48995299
  · exact FacP23.primeP629579586347403728089

private theorem hprime_6299 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (3467, 1), (60345977450569, 1), (334698312114403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP3467
  · exact FacP17.primeP60345977450569
  · exact FacP18.primeP334698312114403

private theorem hprime_6300 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (131, 1), (191, 1), (29179, 1), (263591, 1), (1611378150830941373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP191
  · exact FacP2.primeP29179
  · exact FacP4.primeP263591
  · exact FacP21.primeP1611378150830941373

private theorem hprime_6301 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5766107, 1), (28628109397, 1), (13147789960394591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP5766107
  · exact FacP13.primeP28628109397
  · exact FacP19.primeP13147789960394591

private theorem hprime_6302 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (241, 1), (2161, 1), (28081, 1), (39841, 1), (16408289524640777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP0.primeP241
  · exact FacP0.primeP2161
  · exact FacP1.primeP28081
  · exact FacP2.primeP39841
  · exact FacP20.primeP16408289524640777

private theorem hprime_6303 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2979582239, 1), (65605913357, 1), (11100862449493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP2979582239
  · exact FacP14.primeP65605913357
  · exact FacP16.primeP11100862449493

private theorem hprime_6304 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (19073, 1), (12139573, 1), (131492519, 1), (71268752292509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP19073
  · exact FacP8.primeP12139573
  · exact FacP10.primeP131492519
  · exact FacP17.primeP71268752292509

private theorem hprime_6305 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1709, 1), (225371, 1), (5633028455255709342269131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1709
  · exact FacP4.primeP225371
  · exact FacP26.primeP5633028455255709342269131

private theorem hprime_6306 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (953, 1), (19130840947571082306680147477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP953
  · exact FacP27.primeP19130840947571082306680147477

private theorem hprime_6307 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (151, 1), (350406808157129291392036597079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP28.primeP350406808157129291392036597079

private theorem hprime_6308 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (32375004265009755604050941264767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP29.primeP32375004265009755604050941264767

private theorem hprime_6309 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (6601558891901, 1), (1720270137678258449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP16.primeP6601558891901
  · exact FacP21.primeP1720270137678258449

private theorem hprime_6310 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (50867, 1), (589793, 1), (10328244395224971753427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP50867
  · exact FacP5.primeP589793
  · exact FacP24.primeP10328244395224971753427

private theorem hprime_6311 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (56263, 1), (27019931090318846345337691003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP56263
  · exact FacP28.primeP27019931090318846345337691003

private theorem hprime_6312 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (167, 1), (13625699, 1), (136153922586324552274019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP8.primeP13625699
  · exact FacP25.primeP136153922586324552274019

private theorem hprime_6313 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (4999, 1), (13992970527351814422946661861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP4999
  · exact FacP27.primeP13992970527351814422946661861

private theorem hprime_6314 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (581905075189, 1), (14499507282337816133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP15.primeP581905075189
  · exact FacP22.primeP14499507282337816133

private theorem hprime_6315 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (179304011, 1), (12091141877633555944976719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP179304011
  · exact FacP26.primeP12091141877633555944976719

private theorem hprime_6316 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4988681, 1), (434565604140717410592445769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP4988681
  · exact FacP27.primeP434565604140717410592445769

private theorem hprime_6317 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (23, 1), (53, 1), (1567, 1), (357194801, 1), (3436646971687427951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP1567
  · exact FacP10.primeP357194801
  · exact FacP21.primeP3436646971687427951

private theorem hprime_6318 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (67, 1), (39461, 1), (66301, 1), (1313999, 1), (154286840571163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP67
  · exact FacP2.primeP39461
  · exact FacP3.primeP66301
  · exact FacP6.primeP1313999
  · exact FacP18.primeP154286840571163

private theorem hprime_6319 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (53569, 1), (10976143, 1), (216844127843281650451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP2.primeP53569
  · exact FacP8.primeP10976143
  · exact FacP23.primeP216844127843281650451

private theorem hprime_6320 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (71, 1), (138944885093615816147094826813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP28.primeP138944885093615816147094826813

private theorem hprime_6321 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (311, 1), (21061757, 1), (25287133, 1), (143788220288719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP8.primeP21061757
  · exact FacP8.primeP25287133
  · exact FacP18.primeP143788220288719

private theorem hprime_6322 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (54667, 1), (382335397, 1), (4507633581456407057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP2.primeP54667
  · exact FacP10.primeP382335397
  · exact FacP22.primeP4507633581456407057

private theorem hprime_6323 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (80314489, 1), (3409097912291, 1), (7913269622641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP80314489
  · exact FacP16.primeP3409097912291
  · exact FacP16.primeP7913269622641

private theorem hprime_6324 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6830060113, 1), (317205308222161333159853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP6830060113
  · exact FacP25.primeP317205308222161333159853

private theorem hprime_6325 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2166085642318358164533923485882639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2166085642318358164533923485882639

private theorem hprime_6326 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (1217, 1), (12211, 1), (458791, 1), (337246321, 1), (2017000861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP0.primeP1217
  · exact FacP1.primeP12211
  · exact FacP5.primeP458791
  · exact FacP10.primeP337246321
  · exact FacP12.primeP2017000861

private theorem hprime_6327 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7372063, 1), (777115753387, 1), (378003017839289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP7372063
  · exact FacP15.primeP777115753387
  · exact FacP18.primeP378003017839289

private theorem hprime_6328 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (19, 2), (53, 1), (353, 1), (4171436081503, 1), (239623398634073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP16.primeP4171436081503
  · exact FacP18.primeP239623398634073

private theorem hprime_6329 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (61, 1), (281, 1), (883, 1), (1187, 1), (199361207, 1), (2978084407769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP281
  · exact FacP0.primeP883
  · exact FacP0.primeP1187
  · exact FacP10.primeP199361207
  · exact FacP16.primeP2978084407769

private theorem hprime_6330 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2164870381694413373336524312003939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2164870381694413373336524312003939

private theorem hprime_6331 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (182838062665631, 1), (381918848446533499, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP18.primeP182838062665631
  · exact FacP21.primeP381918848446533499

private theorem hprime_6332 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1447, 1), (59263, 1), (111467, 1), (199441699, 1), (28325153917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP1447
  · exact FacP2.primeP59263
  · exact FacP3.primeP111467
  · exact FacP10.primeP199441699
  · exact FacP13.primeP28325153917

private theorem hprime_6333 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (19, 1), (53, 1), (146033, 1), (62839224709, 1), (36183229200011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP3.primeP146033
  · exact FacP14.primeP62839224709
  · exact FacP17.primeP36183229200011

private theorem hprime_6334 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (29, 1), (53, 1), (1542017579, 1), (531681149467783095689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP11.primeP1542017579
  · exact FacP23.primeP531681149467783095689

private theorem hprime_6335 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (947, 1), (197651, 1), (11558203684462041740794147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP947
  · exact FacP4.primeP197651
  · exact FacP26.primeP11558203684462041740794147

private theorem hprime_6336 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (342108470167, 1), (6323406876255088780267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP342108470167
  · exact FacP24.primeP6323406876255088780267

private theorem hprime_6337 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (167, 1), (571, 1), (232409, 1), (709519, 1), (7240345458850613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP571
  · exact FacP4.primeP232409
  · exact FacP5.primeP709519
  · exact FacP19.primeP7240345458850613

private theorem hprime_6338 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (149, 1), (1116177645681543486975005409847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP28.primeP1116177645681543486975005409847

private theorem hprime_6339 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (16823, 1), (34549, 1), (1215769, 1), (3059372053219483103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP16823
  · exact FacP2.primeP34549
  · exact FacP6.primeP1215769
  · exact FacP21.primeP3059372053219483103

private theorem hprime_6340 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2161671826693464117993622303058189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2161671826693464117993622303058189

private theorem hprime_6341 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (257, 1), (1479459481, 1), (299215233257299453883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP11.primeP1479459481
  · exact FacP23.primeP299215233257299453883

private theorem hprime_6342 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (32503, 1), (136861, 1), (974653, 1), (29323410182794573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP2.primeP32503
  · exact FacP3.primeP136861
  · exact FacP5.primeP974653
  · exact FacP20.primeP29323410182794573

private theorem hprime_6343 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1831, 1), (1180286860086684504872170956439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1831
  · exact FacP28.primeP1180286860086684504872170956439

private theorem hprime_6344 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (89, 1), (74297, 1), (1138740069725175631027609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP3.primeP74297
  · exact FacP25.primeP1138740069725175631027609

private theorem hprime_6345 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (49562530441849, 1), (2294626028835683969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP17.primeP49562530441849
  · exact FacP21.primeP2294626028835683969

private theorem hprime_6346 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (953, 1), (4598736252742991329706791541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP953
  · exact FacP27.primeP4598736252742991329706791541

private theorem hprime_6347 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2489886541, 1), (867498280057677461883149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP2489886541
  · exact FacP25.primeP867498280057677461883149

private theorem hprime_6348 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (601, 1), (1051, 1), (2116720551431, 1), (1615441354528289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP601
  · exact FacP0.primeP1051
  · exact FacP16.primeP2116720551431
  · exact FacP19.primeP1615441354528289

private theorem hprime_6349 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (9059, 1), (260329, 1), (5559133, 1), (3830863137347971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP9059
  · exact FacP4.primeP260329
  · exact FacP7.primeP5559133
  · exact FacP19.primeP3830863137347971

private theorem hprime_6350 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 2), (31, 1), (53, 1), (21503, 1), (6123985301229476835348097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP21503
  · exact FacP26.primeP6123985301229476835348097

private theorem hprime_6351 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (4751, 1), (23920554951438827367264504011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP4751
  · exact FacP28.primeP23920554951438827367264504011

private theorem hprime_6352 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (121940971, 1), (4103959904477, 1), (4313471586817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP121940971
  · exact FacP16.primeP4103959904477
  · exact FacP16.primeP4313471586817

private theorem hprime_6353 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (69626941722315875835631638856819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP69626941722315875835631638856819

private theorem hprime_6354 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9133, 1), (29573, 1), (26211767, 1), (304843479559578353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP9133
  · exact FacP2.primeP29573
  · exact FacP8.primeP26211767
  · exact FacP21.primeP304843479559578353

private theorem hprime_6355 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2841869, 1), (3828667976869, 1), (198337975169449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2841869
  · exact FacP16.primeP3828667976869
  · exact FacP18.primeP198337975169449

private theorem hprime_6356 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9439, 1), (20879, 1), (18698909, 1), (424832878069504621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP9439
  · exact FacP1.primeP20879
  · exact FacP8.primeP18698909
  · exact FacP21.primeP424832878069504621

private theorem hprime_6357 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3323729, 1), (147683007599, 1), (4395949256592659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3323729
  · exact FacP14.primeP147683007599
  · exact FacP19.primeP4395949256592659

private theorem hprime_6358 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (23, 1), (11701, 1), (6279551342448303923236296799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP11701
  · exact FacP27.primeP6279551342448303923236296799

private theorem hprime_6359 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (4129, 1), (144461, 1), (46198390349, 1), (1168263291617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP4129
  · exact FacP3.primeP144461
  · exact FacP14.primeP46198390349
  · exact FacP15.primeP1168263291617

private theorem hprime_6360 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (3069637, 1), (4475179934444646201339001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP7.primeP3069637
  · exact FacP26.primeP4475179934444646201339001

private theorem hprime_6361 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (14282222866134701135893020768589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP29.primeP14282222866134701135893020768589

private theorem hprime_6362 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (32933, 1), (171287201, 1), (382282116893973733223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP32933
  · exact FacP10.primeP171287201
  · exact FacP23.primeP382282116893973733223

private theorem hprime_6363 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (14469861139271592107794568911361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP29.primeP14469861139271592107794568911361

private theorem hprime_6364 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (107, 1), (197, 1), (411529, 1), (86768299, 1), (58456778402879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP197
  · exact FacP5.primeP411529
  · exact FacP9.primeP86768299
  · exact FacP17.primeP58456778402879

private theorem hprime_6365 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (113, 1), (3001, 1), (41993653613, 1), (6581817590261747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP3001
  · exact FacP13.primeP41993653613
  · exact FacP19.primeP6581817590261747

private theorem hprime_6366 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (379, 1), (431, 1), (87767, 1), (1009064482978234538627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP379
  · exact FacP0.primeP431
  · exact FacP3.primeP87767
  · exact FacP23.primeP1009064482978234538627

private theorem hprime_6367 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7753, 1), (3959257999, 1), (70216109645277797987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7753
  · exact FacP12.primeP3959257999
  · exact FacP22.primeP70216109645277797987

private theorem hprime_6368 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (465930090252373, 1), (4625502018029201143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP465930090252373
  · exact FacP22.primeP4625502018029201143

private theorem hprime_6369 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (24451345673, 1), (561343053365405705819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP13.primeP24451345673
  · exact FacP23.primeP561343053365405705819

private theorem hprime_6370 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (653357, 1), (4580897, 1), (102839120905864207063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP653357
  · exact FacP7.primeP4580897
  · exact FacP23.primeP102839120905864207063

private theorem hprime_6371 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (155387, 1), (2464056209, 1), (5627092231748898473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP155387
  · exact FacP12.primeP2464056209
  · exact FacP22.primeP5627092231748898473

private theorem hprime_6372 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (140759, 1), (6565961961799, 1), (54210311219503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP3.primeP140759
  · exact FacP16.primeP6565961961799
  · exact FacP17.primeP54210311219503

private theorem hprime_6373 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2617, 1), (16304064037, 1), (50483794224025324871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2617
  · exact FacP13.primeP16304064037
  · exact FacP22.primeP50483794224025324871

private theorem hprime_6374 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1847, 1), (1166121916998958894577087200847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1847
  · exact FacP28.primeP1166121916998958894577087200847

private theorem hprime_6375 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (263, 1), (5927, 1), (1993711, 1), (99000068226798790867, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP0.primeP5927
  · exact FacP6.primeP1993711
  · exact FacP23.primeP99000068226798790867

private theorem hprime_6376 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2879, 1), (4999, 1), (1660783, 1), (90089754244804172423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2879
  · exact FacP0.primeP4999
  · exact FacP6.primeP1660783
  · exact FacP23.primeP90089754244804172423

private theorem hprime_6377 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (8377, 1), (8291601927754735852003657957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP8377
  · exact FacP27.primeP8291601927754735852003657957

private theorem hprime_6378 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (12919, 1), (22193, 1), (577664856792804338126879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP12919
  · exact FacP1.primeP22193
  · exact FacP25.primeP577664856792804338126879

private theorem hprime_6379 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4051, 1), (7077199, 1), (13934324281, 1), (5389172147081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4051
  · exact FacP7.primeP7077199
  · exact FacP13.primeP13934324281
  · exact FacP16.primeP5389172147081

private theorem hprime_6380 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2152817309917877127680774329796159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2152817309917877127680774329796159

private theorem hprime_6381 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1493, 1), (29563511, 1), (41698812091, 1), (1169571925213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1493
  · exact FacP9.primeP29563511
  · exact FacP13.primeP41698812091
  · exact FacP15.primeP1169571925213

private theorem hprime_6382 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (6663693627848766312208818982043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP6663693627848766312208818982043

private theorem hprime_6383 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2152211501117209232209881683631209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2152211501117209232209881683631209

private theorem hprime_6384 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (307389559350967862324898827763527, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP307389559350967862324898827763527

private theorem hprime_6385 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (67, 1), (941, 1), (2625056302157647345603402349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP941
  · exact FacP27.primeP2625056302157647345603402349

private theorem hprime_6386 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (33119, 1), (15073133, 1), (4309642078174938144667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP33119
  · exact FacP8.primeP15073133
  · exact FacP24.primeP4309642078174938144667

private theorem hprime_6387 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (164071, 1), (13112393488285606797747653009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP164071
  · exact FacP27.primeP13112393488285606797747653009

private theorem hprime_6388 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (4019, 1), (1794641321809193377471605443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP4019
  · exact FacP27.primeP1794641321809193377471605443

private theorem hprime_6389 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (41, 1), (53, 1), (9011, 1), (13477, 1), (688637, 1), (27277001551352807, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP9011
  · exact FacP1.primeP13477
  · exact FacP5.primeP688637
  · exact FacP20.primeP27277001551352807

private theorem hprime_6390 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (4651, 1), (393187, 1), (10836470137, 1), (281064631831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP0.primeP4651
  · exact FacP5.primeP393187
  · exact FacP13.primeP10836470137
  · exact FacP15.primeP281064631831

private theorem hprime_6391 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (25031077, 1), (375197733180978703997173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP8.primeP25031077
  · exact FacP25.primeP375197733180978703997173

private theorem hprime_6392 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (22757195313737, 1), (94500048404283095447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP22757195313737
  · exact FacP23.primeP94500048404283095447

private theorem hprime_6393 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (349, 1), (51776115486033599081527040969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP28.primeP51776115486033599081527040969

private theorem hprime_6394 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (14149, 1), (254655341, 1), (1082985894170458801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP14149
  · exact FacP10.primeP254655341
  · exact FacP21.primeP1082985894170458801

private theorem hprime_6395 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6299, 1), (7927, 1), (22679, 1), (806208877, 1), (2354524138801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6299
  · exact FacP0.primeP7927
  · exact FacP1.primeP22679
  · exact FacP11.primeP806208877
  · exact FacP16.primeP2354524138801

private theorem hprime_6396 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (61, 1), (587, 1), (5953, 1), (359085157429, 1), (1477893488809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP587
  · exact FacP0.primeP5953
  · exact FacP15.primeP359085157429
  · exact FacP15.primeP1477893488809

private theorem hprime_6397 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (8669, 1), (21319, 1), (6549093469, 1), (5899158003001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP8669
  · exact FacP1.primeP21319
  · exact FacP12.primeP6549093469
  · exact FacP16.primeP5899158003001

private theorem hprime_6398 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8837, 1), (605123, 1), (2983073, 1), (134723959719411593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8837
  · exact FacP5.primeP605123
  · exact FacP7.primeP2983073
  · exact FacP20.primeP134723959719411593

private theorem hprime_6399 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (8008159373, 1), (2374458206875464947711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP12.primeP8008159373
  · exact FacP23.primeP2374458206875464947711

def facTablePart_15 : List BandCFacEntry := [
  { C := 3380195, D := 1824768, P := 2174129214661, Q := 2013677352960, lo := 1007918, hi := 2015833, k := 7291261187665, N0 := 54007570923348982974356516170850863535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (19819, 1), (14734507, 1), (7669199429424562059773, 1)], hprime := hprime_6000, heq := rfl },
  { C := 3380195, D := 1824768, P := 2173949251147, Q := 2013510670080, lo := 1008305, hi := 2016606, k := 7287860249215, N0 := 53998630321046914669659065095898905985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2853691770551, 1), (25312015113602089219, 1)], hprime := hprime_6001, heq := rfl },
  { C := 3380195, D := 1824768, P := 2173849271417, Q := 2013418068480, lo := 1008520, hi := 2017036, k := 7285970838965, N0 := 53993663639560203908748875463138204235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (3559, 1), (18553, 1), (1082351, 1), (2409916098555755789, 1)], hprime := hprime_6002, heq := rfl },
  { C := 3380195, D := 1824768, P := 2173769287633, Q := 2013343987200, lo := 1008692, hi := 2017381, k := 7284459310765, N0 := 53989690458835403567180469395781841235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (30361646625881, 1), (1208838866535365629, 1)], hprime := hprime_6003, heq := rfl },
  { C := 3380195, D := 1824768, P := 2173669307903, Q := 2013251385600, lo := 1008907, hi := 2017811, k := 7282569900515, N0 := 53984724188510113474169643860151635485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (737801, 1), (2500523, 1), (46657399, 1), (26007164394307, 1)], hprime := hprime_6004, heq := rfl },
  { C := 3380195, D := 1824768, P := 2173649311957, Q := 2013232865280, lo := 1008950, hi := 2017898, k := 7282192018465, N0 := 53983730961855816833427436359500960735, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (83, 1), (307, 1), (2111, 1), (9433, 1), (13669, 1), (72211, 1), (103947137999, 1)], hprime := hprime_6005, heq := rfl },
  { C := 3380195, D := 1824768, P := 2173529336281, Q := 2013121743360, lo := 1009209, hi := 2018415, k := 7279924726165, N0 := 53977771793805366633993894600924477035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (53, 1), (2447, 1), (2789, 1), (98101, 1), (8550568906651640153, 1)], hprime := hprime_6006, heq := rfl },
  { C := 3380195, D := 1824768, P := 2173429356551, Q := 2013029141760, lo := 1009424, hi := 2018846, k := 7278035315915, N0 := 53972806071695304098182221194801599285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (167, 1), (11390441, 1), (37955002795158587113687, 1)], hprime := hprime_6007, heq := rfl },
  { C := 3380195, D := 1824768, P := 2173249393037, Q := 2012862458880, lo := 1009813, hi := 2019622, k := 7274634377465, N0 := 53963868347523180468780318799763113735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (95959, 1), (41867294678911397821171703, 1)], hprime := hprime_6008, heq := rfl },
  { C := 3380195, D := 1824768, P := 190695510287, Q := 176622082560, lo := 1009848, hi := 2019692, k := 638303126195, N0 := 415494114586967223208451862080208205, pe := [(5, 1), (7, 1), (11871260416770492091670053202291663, 1)], hprime := hprime_6009, heq := rfl },
  { C := 3380195, D := 1824768, P := 2173229397091, Q := 2012843938560, lo := 1009856, hi := 2019709, k := 7274256495415, N0 := 53962875312744213473057814544440003785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (733, 1), (3052838579167422441923367682223, 1)], hprime := hprime_6010, heq := rfl },
  { C := 3380195, D := 1824768, P := 2173189405199, Q := 2012806897920, lo := 1009942, hi := 2019881, k := 7273500731315, N0 := 53960889270597040859472763640269150285, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (2245277, 1), (6345407, 1), (277736087, 1), (4752073477, 1)], hprime := hprime_6011, heq := rfl },
  { C := 3380195, D := 1824768, P := 2173169409253, Q := 2012788377600, lo := 1009985, hi := 2019968, k := 7273122849265, N0 := 53959896263228835241610216991421406735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (232172959, 1), (507245966664677174460809, 1)], hprime := hprime_6012, heq := rfl },
  { C := 3380195, D := 1824768, P := 2173069429523, Q := 2012695776000, lo := 1010201, hi := 2020400, k := 7271233439015, N0 := 53954931363441614041597271779559520985, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (479, 1), (15622019530028168918958556759, 1)], hprime := hprime_6013, heq := rfl },
  { C := 3380195, D := 1824768, P := 2172949453847, Q := 2012584654080, lo := 1010461, hi := 2020918, k := 7268966146715, N0 := 53948973785215323758041271196554288485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (665105575481, 1), (3363607663100645613119, 1)], hprime := hprime_6014, heq := rfl },
  { C := 3380195, D := 1824768, P := 2172929457901, Q := 2012566133760, lo := 1010504, hi := 2021005, k := 7268588264665, N0 := 53947980887490163651618554973608010535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (36763513, 1), (289561717, 1), (210150187143422129, 1)], hprime := hprime_6015, heq := rfl },
  { C := 3380195, D := 1824768, P := 2172889466009, Q := 2012529093120, lo := 1010590, hi := 2021178, k := 7267832500565, N0 := 53945995119450604816633080134190821035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (89, 1), (49433, 1), (15513977, 1), (1130170135278219829, 1)], hprime := hprime_6016, heq := rfl },
  { C := 3380195, D := 1824768, P := 1820520905597, Q := 1686164014080, lo := 10108027, hi := 20216051, k := 608795015465, N0 := 37868220201180946992933874724616619735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (277, 1), (63696834772309903202978384513, 1)], hprime := hprime_6017, heq := rfl },
  { C := 3380195, D := 1824768, P := 2172749494387, Q := 2012399450880, lo := 1010893, hi := 2021783, k := 7265187326215, N0 := 53939045219125143361713473064222004985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (907, 1), (86287, 1), (796924652621, 1), (35862954874051, 1)], hprime := hprime_6018, heq := rfl },
  { C := 3380195, D := 1824768, P := 2172689506549, Q := 2012343889920, lo := 1011023, hi := 2022043, k := 7264053680065, N0 := 53936066827468038198904858066612201535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2236618985173876765453238982650309, 1)], hprime := hprime_6019, heq := rfl },
  { C := 3380195, D := 1824768, P := 2172649514657, Q := 2012306849280, lo := 1011110, hi := 2022216, k := 7263297915965, N0 := 53934081278714570386799044078997943235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (583291, 1), (3834341089620247921087206979, 1)], hprime := hprime_6020, heq := rfl },
  { C := 3380195, D := 1824768, P := 2172629518711, Q := 2012288328960, lo := 1011153, hi := 2022303, k := 7262920033915, N0 := 53933088518043217169676115888428497285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (449, 1), (1114567, 1), (15439937, 1), (41349659688546647, 1)], hprime := hprime_6021, heq := rfl },
  { C := 3380195, D := 1824768, P := 2172269591683, Q := 2011954963200, lo := 1011933, hi := 2023863, k := 7256118157015, N0 := 53915220388372257799480992027274354985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2235754525746309674454944724332339, 1)], hprime := hprime_6022, heq := rfl },
  { C := 3380195, D := 1824768, P := 2172089628169, Q := 2011788280320, lo := 1012324, hi := 2024644, k := 7252717218565, N0 := 53906287433672613917711713158949623035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (751, 1), (4090033, 1), (4191136459, 1), (5601339706187, 1)], hprime := hprime_6023, heq := rfl },
  { C := 3380195, D := 1824768, P := 2171969652493, Q := 2011677158400, lo := 1012584, hi := 2025166, k := 7250449926265, N0 := 53900332541700938664431558010530297735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (2977619, 1), (18809057, 1), (175809432309780229, 1)], hprime := hprime_6024, heq := rfl },
  { C := 3380195, D := 1824768, P := 2171849676817, Q := 2011566036480, lo := 1012845, hi := 2025687, k := 7248182633965, N0 := 53894377978658399945470894139815369235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4609513, 1), (484843026456160365215669753, 1)], hprime := hprime_6025, heq := rfl },
  { C := 3380195, D := 1824768, P := 2171789688979, Q := 2011510475520, lo := 1012976, hi := 2025948, k := 7247048987815, N0 := 53891400820485556786360371433597053785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2039, 1), (6121, 1), (46133, 1), (4700071, 1), (117971864968361, 1)], hprime := hprime_6026, heq := rfl },
  { C := 3380195, D := 1824768, P := 2171749697087, Q := 2011473434880, lo := 1013063, hi := 2026122, k := 7246293223715, N0 := 53889416094054930310053285640243787485, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (229, 1), (78250561643227, 1), (3041651194303313, 1)], hprime := hprime_6027, heq := rfl },
  { C := 3380195, D := 1824768, P := 2171629721411, Q := 2011362312960, lo := 1013324, hi := 2026644, k := 7244025931415, N0 := 53883462134049141904011689111986919785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (691573, 1), (3230949698059261823417770183, 1)], hprime := hprime_6028, heq := rfl },
  { C := 3380195, D := 1824768, P := 2171569733573, Q := 2011306752000, lo := 1013454, hi := 2026906, k := 7242892285265, N0 := 53880485277394673901360700076997634735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (3244273, 1), (22215963144359054168750203, 1)], hprime := hprime_6029, heq := rfl },
  { C := 3380195, D := 1824768, P := 2171549737627, Q := 2011288231680, lo := 1013498, hi := 2026993, k := 7242514403215, N0 := 53879493010117025485717008802984783985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2234272984039685900299274675636939, 1)], hprime := hprime_6030, heq := rfl },
  { C := 3380195, D := 1824768, P := 2171249798437, Q := 2011010426880, lo := 1014152, hi := 2028300, k := 7236846172465, N0 := 53864610097382754365459943951806678735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (1361, 1), (2058841289, 1), (61318554376569241457, 1)], hprime := hprime_6031, heq := rfl },
  { C := 3380195, D := 1824768, P := 2171189810599, Q := 2010954865920, lo := 1014282, hi := 2028562, k := 7235712526315, N0 := 53861633761532752542148149439849355285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (22739, 1), (7835363, 1), (115009913079419836043, 1)], hprime := hprime_6032, heq := rfl },
  { C := 3380195, D := 1824768, P := 2171129822761, Q := 2010899304960, lo := 1014413, hi := 2028824, k := 7234578880165, N0 := 53858657507915034852416227747318131035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (2421449, 1), (485954311327, 1), (4227183985967, 1)], hprime := hprime_6033, heq := rfl },
  { C := 3380195, D := 1824768, P := 2170769895733, Q := 2010565939200, lo := 1015200, hi := 2030396, k := 7227777003265, N0 := 53840801713086695519202026800078868735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (83, 1), (111187, 1), (845027, 1), (6466781, 1), (1924888472909, 1)], hprime := hprime_6034, heq := rfl },
  { C := 3380195, D := 1824768, P := 2170729903841, Q := 2010528898560, lo := 1015287, hi := 2030571, k := 7227021239165, N0 := 53838817918621955890133499626888060035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (2251, 1), (3919, 1), (19467677311477813842778897, 1)], hprime := hprime_6035, heq := rfl },
  { C := 3380195, D := 1824768, P := 2170669916003, Q := 2010473337600, lo := 1015418, hi := 2030834, k := 7225887593015, N0 := 53835842295451749891180602883290262985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (307, 1), (5351, 1), (194139040796159266763655761, 1)], hprime := hprime_6036, heq := rfl },
  { C := 3380195, D := 1824768, P := 2170369976813, Q := 2010195532800, lo := 1016075, hi := 2032147, k := 7220219362265, N0 := 53820965413084981900114211456692765735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1567, 1), (11519, 1), (253361, 1), (488023435809696050413, 1)], hprime := hprime_6037, heq := rfl },
  { C := 3380195, D := 1824768, P := 2170250001137, Q := 2010084410880, lo := 1016338, hi := 2032673, k := 7217952069965, N0 := 53815015235764263638746764622036461235, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (677, 1), (2593, 1), (6262229474308215381518983, 1)], hprime := hprime_6038, heq := rfl },
  { C := 3380195, D := 1824768, P := 2170130025461, Q := 2009973288960, lo := 1016601, hi := 2033199, k := 7215684777665, N0 := 53809065387372681911698809065084553535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (257, 1), (26880202548752881887983928919, 1)], hprime := hprime_6039, heq := rfl },
  { C := 3380195, D := 1824768, P := 2169890074109, Q := 2009751045120, lo := 1017128, hi := 2034253, k := 7211150193065, N0 := 53797166677376928060561371784293928535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2230859078473022104937232916620109, 1)], hprime := hprime_6040, heq := rfl },
  { C := 3380195, D := 1824768, P := 2169830086271, Q := 2009695484160, lo := 1017260, hi := 2034516, k := 7210016546915, N0 := 53794192205458699931726694512661520285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (8429, 1), (37807157825409897245690989853, 1)], hprime := hprime_6041, heq := rfl },
  { C := 3380195, D := 1824768, P := 2169590134919, Q := 2009473240320, lo := 1017787, hi := 2035572, k := 7205481962315, N0 := 53782295140108628752186713620392879285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (650407649, 1), (930003700259, 1), (3687073106749, 1)], hprime := hprime_6042, heq := rfl },
  { C := 3380195, D := 1824768, P := 2169570138973, Q := 2009454720000, lo := 1017831, hi := 2035660, k := 7205104080265, N0 := 53781303777386105805921623360067119735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (13463959, 1), (165642310428574573761518171, 1)], hprime := hprime_6043, heq := rfl },
  { C := 3380195, D := 1824768, P := 2169470159243, Q := 2009362118400, lo := 1018051, hi := 2036100, k := 7203214670015, N0 := 53776347100827297963895960090815153985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (8050526111843340606030514149007, 1)], hprime := hprime_6044, heq := rfl },
  { C := 3380195, D := 1824768, P := 133718339303, Q := 123849855360, lo := 1018440, hi := 2036877, k := 443810808875, N0 := 204298832611065910862029284873632725, pe := [(5, 2), (7, 1), (19, 1), (23, 1), (251, 1), (35591, 1), (9694885939, 1), (30845355745049, 1)], hprime := hprime_6045, heq := rfl },
  { C := 3380195, D := 1824768, P := 2169290195729, Q := 2009195435520, lo := 1018448, hi := 2036893, k := 7199813731565, N0 := 53767425658647432783308875942144310035, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (23238565153, 1), (2340123678074657569433, 1)], hprime := hprime_6046, heq := rfl },
  { C := 3380195, D := 1824768, P := 2169230207891, Q := 2009139874560, lo := 1018580, hi := 2037157, k := 7198680085415, N0 := 53764452009052045990272926864772893785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (411491, 1), (264919073191, 1), (20451934325522039, 1)], hprime := hprime_6047, heq := rfl },
  { C := 3380195, D := 1824768, P := 2169030248431, Q := 2008954671360, lo := 1019021, hi := 2038039, k := 7194901264915, N0 := 53754540437633919867118844747167778285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1847, 1), (12611, 1), (319811, 1), (299238913054743722257, 1)], hprime := hprime_6048, heq := rfl },
  { C := 3380195, D := 1824768, P := 2168750305187, Q := 2008695386880, lo := 1019639, hi := 2039276, k := 7189610916215, N0 := 53740665772651180454860755745141134985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2129, 1), (270821, 1), (2044673, 1), (1890313845086914727, 1)], hprime := hprime_6049, heq := rfl },
  { C := 3380195, D := 1824768, P := 2168730309241, Q := 2008676866560, lo := 1019683, hi := 2039364, k := 7189233034165, N0 := 53739674793679316798635071975470505035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9859, 1), (226034588395860449668272347651, 1)], hprime := hprime_6050, heq := rfl },
  { C := 3380195, D := 1824768, P := 2168670321403, Q := 2008621305600, lo := 1019816, hi := 2039629, k := 7188099388015, N0 := 53736701911585248585677935879409347985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (26847611176159041433331719186633, 1)], hprime := hprime_6051, heq := rfl },
  { C := 3380195, D := 1824768, P := 2168570341673, Q := 2008528704000, lo := 1020037, hi := 2040071, k := 7186209977765, N0 := 53731747290833544083149093095809862235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (14197, 1), (588773, 1), (38080372593574093200167, 1)], hprime := hprime_6052, heq := rfl },
  { C := 3380195, D := 1824768, P := 2168550345727, Q := 2008510183680, lo := 1020081, hi := 2040160, k := 7185832095715, N0 := 53730756394093964560503282145565331485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3229, 1), (58453, 1), (11804859910366886982818447, 1)], hprime := hprime_6053, heq := rfl },
  { C := 3380195, D := 1824768, P := 1820220966407, Q := 1685886209280, lo := 10201342, hi := 20402681, k := 603126784715, N0 := 37855743268026617530455718248724274485, pe := [(5, 1), (7, 1), (13, 1), (19, 3), (53, 1), (228867280157745240141968796421, 1)], hprime := hprime_6054, heq := rfl },
  { C := 3380195, D := 1824768, P := 2168330390321, Q := 2008306460160, lo := 1020568, hi := 2041134, k := 7181675393165, N0 := 53719857132995340124318429035333554035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (26723, 1), (205633, 1), (405386759142285110427851, 1)], hprime := hprime_6055, heq := rfl },
  { C := 3380195, D := 1824768, P := 1820200970461, Q := 1685867688960, lo := 10207626, hi := 20415248, k := 602748902665, N0 := 37854911545578359240583728100932428535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (353, 1), (3677, 1), (2312201, 1), (2170321171371739129, 1)], hprime := hprime_6056, heq := rfl },
  { C := 3380195, D := 1824768, P := 2168150426807, Q := 2008139777280, lo := 1020967, hi := 2041931, k := 7178274454715, N0 := 53710940378055670557784095593950364485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (318183349889254883195308762145377, 1)], hprime := hprime_6057, heq := rfl },
  { C := 3380195, D := 1824768, P := 2168070443023, Q := 2008065696000, lo := 1021144, hi := 2042286, k := 7176762926515, N0 := 53706977613420193802999579987233233485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (25667, 1), (189583, 1), (2915206289703825354007, 1)], hprime := hprime_6058, heq := rfl },
  { C := 3380195, D := 1824768, P := 2167970463293, Q := 2007973094400, lo := 1021366, hi := 2042730, k := 7174873516265, N0 := 53702024363206558193468617527402067735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (4547, 1), (10684588903, 1), (405641309721471433, 1)], hprime := hprime_6059, heq := rfl },
  { C := 3380195, D := 1824768, P := 2167850487617, Q := 2007861972480, lo := 1021633, hi := 2043262, k := 7172606223965, N0 := 53696080764468570618490996246833699235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (3780419781449637762073919025301, 1)], hprime := hprime_6060, heq := rfl },
  { C := 3380195, D := 1824768, P := 2167590540319, Q := 2007621208320, lo := 1022210, hi := 2044417, k := 7167693757315, N0 := 53683204095612607594607738272171484285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1543, 1), (19862746139, 1), (10376428659844366381, 1)], hprime := hprime_6061, heq := rfl },
  { C := 3380195, D := 1824768, P := 2167470564643, Q := 2007510086400, lo := 1022477, hi := 2044951, k := 7165426465015, N0 := 53677261538483552378308506037667038985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (503, 1), (5227, 1), (86423, 1), (515584272418221887987, 1)], hprime := hprime_6062, heq := rfl },
  { C := 3380195, D := 1824768, P := 2167430572751, Q := 2007473045760, lo := 1022566, hi := 2045129, k := 7164670700915, N0 := 53675280759202564313835315576766534285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (240644479, 1), (40746029851555445354123, 1)], hprime := hprime_6063, heq := rfl },
  { C := 3380195, D := 1824768, P := 2167370584913, Q := 2007417484800, lo := 1022700, hi := 2045396, k := 7163537054765, N0 := 53672309658807985661775423901604193235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3537929807, 1), (629091483801902860613327, 1)], hprime := hprime_6064, heq := rfl },
  { C := 3380195, D := 1824768, P := 2167350588967, Q := 2007398964480, lo := 1022744, hi := 2045485, k := 7163159172715, N0 := 53671319310283633696328765080866990485, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (1244143, 1), (4745077981173579033332449, 1)], hprime := hprime_6065, heq := rfl },
  { C := 3380195, D := 1824768, P := 2167170625453, Q := 2007232281600, lo := 1023145, hi := 2046287, k := 7159758234265, N0 := 53662406584725886675208199791362661735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (157, 1), (191, 1), (229, 1), (241, 1), (419, 1), (458442921693592965431, 1)], hprime := hprime_6066, heq := rfl },
  { C := 3380195, D := 1824768, P := 2167130633561, Q := 2007195240960, lo := 1023234, hi := 2046465, k := 7159002470165, N0 := 53660426079552512389334585395215821035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 2), (67, 1), (84463, 1), (8190038693, 1), (29221467876571, 1)], hprime := hprime_6067, heq := rfl },
  { C := 3380195, D := 1824768, P := 2167070645723, Q := 2007139680000, lo := 1023368, hi := 2046732, k := 7157868824015, N0 := 53657455390319354405174057817183975985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (130886207974824930553777994699867, 1)], hprime := hprime_6068, heq := rfl },
  { C := 3380195, D := 1824768, P := 2166990661939, Q := 2007065598720, lo := 1023546, hi := 2047089, k := 7156357295815, N0 := 53653494599258696856306489876693225785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (65579, 1), (242551, 1), (4068012071, 1), (34384337057801, 1)], hprime := hprime_6069, heq := rfl },
  { C := 3380195, D := 1824768, P := 2166870686263, Q := 2006954476800, lo := 1023814, hi := 2047625, k := 7154090003515, N0 := 53647553686775324311604714030710764485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1777, 1), (1251916112586468685597435987607, 1)], hprime := hprime_6070, heq := rfl },
  { C := 3380195, D := 1824768, P := 1820100990731, Q := 1685775087360, lo := 10239161, hi := 20478319, k := 600859492415, N0 := 37850753070390874680523565394350030785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (149, 1), (10243, 1), (112919, 1), (293795473207575130333, 1)], hprime := hprime_6071, heq := rfl },
  { C := 3380195, D := 1824768, P := 2166750710587, Q := 2006843354880, lo := 1024082, hi := 2048160, k := 7151822711215, N0 := 53641613103221088301222429462432699985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (167, 1), (6871, 1), (241973, 1), (1144493141668167066857, 1)], hprime := hprime_6072, heq := rfl },
  { C := 3380195, D := 1824768, P := 2166590743019, Q := 2006695192320, lo := 1024439, hi := 2048875, k := 7148799654815, N0 := 53633692836816319340765258692268786785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2224080150811375465094972369573659, 1)], hprime := hprime_6073, heq := rfl },
  { C := 3380195, D := 1824768, P := 190639965209, Q := 176570634240, lo := 1024482, hi := 2048961, k := 629002076885, N0 := 415252096808056836495695836177366315, pe := [(5, 1), (7, 1), (13, 1), (9391, 1), (13907, 1), (6988036138037506830602689, 1)], hprime := hprime_6074, heq := rfl },
  { C := 3380195, D := 1824768, P := 2166350791667, Q := 2006472948480, lo := 1024976, hi := 2049949, k := 7144265070215, N0 := 53621813533639621014477806796037572985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1223, 1), (81632713, 1), (4314442169, 1), (5162248331269, 1)], hprime := hprime_6075, heq := rfl },
  { C := 3380195, D := 1824768, P := 2166170828153, Q := 2006306265600, lo := 1025379, hi := 2050755, k := 7140864131765, N0 := 53612904919696080672350882477838204235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (167, 1), (164321, 1), (184136339243, 1), (19129569291643, 1)], hprime := hprime_6076, heq := rfl },
  { C := 3380195, D := 1824768, P := 2166090844369, Q := 2006232184320, lo := 1025558, hi := 2051113, k := 7139352603565, N0 := 53608945773281105795080770925869438035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1307, 1), (118973, 1), (15119208463, 1), (945577098217313, 1)], hprime := hprime_6077, heq := rfl },
  { C := 3380195, D := 1824768, P := 2166050852477, Q := 2006195143680, lo := 1025648, hi := 2051292, k := 7138596839465, N0 := 53606966254895141112165630362835787735, pe := [(5, 1), (7, 2), (13, 2), (17, 1), (53, 1), (467, 1), (129917, 1), (23684312691827201660033, 1)], hprime := hprime_6078, heq := rfl },
  { C := 3380195, D := 1824768, P := 2166030856531, Q := 2006176623360, lo := 1025692, hi := 2051382, k := 7138218957415, N0 := 53605976509407539459638038884556645785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (329436949, 1), (4206255979, 1), (1604197884832229, 1)], hprime := hprime_6079, heq := rfl },
  { C := 3380195, D := 1824768, P := 1820041002893, Q := 1685719526400, lo := 10258178, hi := 20516353, k := 599725846265, N0 := 37848258094921429455927298196302057735, pe := [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (61, 1), (143791, 1), (623469473890907438822897, 1)], hprime := hprime_6080, heq := rfl },
  { C := 3380195, D := 1824768, P := 2165970868693, Q := 2006121062400, lo := 1025827, hi := 2051651, k := 7137085311265, N0 := 53603007327766257257775179662669952735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (138547, 1), (948659, 1), (14157575371, 1), (1194553897783, 1)], hprime := hprime_6081, heq := rfl },
  { C := 3380195, D := 1824768, P := 2165730917341, Q := 2005898818560, lo := 1026365, hi := 2052728, k := 7132550726665, N0 := 53591131423523969786122470969384172535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2222315215572215209874454529105709, 1)], hprime := hprime_6082, heq := rfl },
  { C := 3380195, D := 1824768, P := 133701819649, Q := 123834553920, lo := 1026419, hi := 2052835, k := 440306529565, N0 := 204248355738518545789242185453112035, pe := [(5, 1), (7, 1), (23, 2), (15078319, 1), (826504139, 1), (885190802429309, 1)], hprime := hprime_6083, heq := rfl },
  { C := 3380195, D := 1824768, P := 2165630937611, Q := 2005806216960, lo := 1026590, hi := 2053177, k := 7130661316415, N0 := 53586183518408802859283241772249454785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (28859, 1), (63920745407, 1), (172085553014112649, 1)], hprime := hprime_6084, heq := rfl },
  { C := 3380195, D := 1824768, P := 2165330998421, Q := 2005528412160, lo := 1027264, hi := 2054526, k := 7124993085665, N0 := 53571341173601370971763434504613621535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (499, 1), (184680581, 1), (480025639, 1), (50217957029549, 1)], hprime := hprime_6085, heq := rfl },
  { C := 3380195, D := 1824768, P := 2165271010583, Q := 2005472851200, lo := 1027399, hi := 2054796, k := 7123859439515, N0 := 53568372951336736994999091509364752485, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (746267, 1), (7386214330767311978530439, 1)], hprime := hprime_6086, heq := rfl },
  { C := 3380195, D := 1824768, P := 2165251014637, Q := 2005454330880, lo := 1027444, hi := 2054886, k := 7123481557465, N0 := 53567383562189033254650948915265373735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (107, 1), (349, 1), (368395537879, 1), (7020398521794419, 1)], hprime := hprime_6087, heq := rfl },
  { C := 3380195, D := 1824768, P := 2165091047069, Q := 2005306168320, lo := 1027805, hi := 2055606, k := 7120458501065, N0 := 53559468777936539866185299440174740535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (18776221, 1), (20669107, 1), (5722938682224741547, 1)], hprime := hprime_6088, heq := rfl },
  { C := 3380195, D := 1824768, P := 2165071051123, Q := 2005287648000, lo := 1027850, hi := 2055696, k := 7120080619015, N0 := 53558479471021120259417029665501460985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (587, 1), (11867, 1), (45547431249527220104412413, 1)], hprime := hprime_6089, heq := rfl },
  { C := 3380195, D := 1824768, P := 2164791107879, Q := 2005028363520, lo := 1028481, hi := 2056959, k := 7114790270315, N0 := 53544630133581893989759769046713371285, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (13791222991690152900828398356919, 1)], hprime := hprime_6090, heq := rfl },
  { C := 3380195, D := 1824768, P := 2164651136257, Q := 2004898721280, lo := 1028797, hi := 2057591, k := 7112145095965, N0 := 53537706136425934612500100095965803235, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (109, 1), (263, 1), (4019, 1), (421783, 1), (210534578591418863, 1)], hprime := hprime_6091, heq := rfl },
  { C := 3380195, D := 1824768, P := 2164491168689, Q := 2004750558720, lo := 1029158, hi := 2058314, k := 7109122039565, N0 := 53529793545034351452831059138904482035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (4007, 1), (39569, 1), (1076937581423115493106371, 1)], hprime := hprime_6092, heq := rfl },
  { C := 3380195, D := 1824768, P := 2164371193013, Q := 2004639436800, lo := 1029430, hi := 2058856, k := 7106854747265, N0 := 53523859485241323373118684911763620735, pe := [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (114167, 1), (29329364371, 1), (2309590682239471, 1)], hprime := hprime_6093, heq := rfl },
  { C := 3380195, D := 1824768, P := 1819921027217, Q := 1685608404480, lo := 10296428, hi := 20592853, k := 597458553965, N0 := 37843268390679391407474382258484409235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (7537, 1), (92381, 1), (4590275005841137252207, 1)], hprime := hprime_6094, heq := rfl },
  { C := 3380195, D := 1824768, P := 2164071253823, Q := 2004361632000, lo := 1030109, hi := 2060214, k := 7101186516515, N0 := 53509025774823725511485523683868203485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2218910461323811963984471228856239, 1)], hprime := hprime_6095, heq := rfl },
  { C := 3380195, D := 1824768, P := 1819901031271, Q := 1685589884160, lo := 10302831, hi := 20605659, k := 597080671915, N0 := 37842436805284940006902180143069395285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (3517, 1), (9803, 1), (6502231341801133796363887, 1)], hprime := hprime_6096, heq := rfl },
  { C := 3380195, D := 1824768, P := 2163871294363, Q := 2004176428800, lo := 1030562, hi := 2061121, k := 7097407696015, N0 := 53499137776660384347894983135078191985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (431, 1), (11867, 1), (172589, 1), (467557, 1), (8058752060077, 1)], hprime := hprime_6097, heq := rfl },
  { C := 3380195, D := 1824768, P := 2163771314633, Q := 2004083827200, lo := 1030789, hi := 2061574, k := 7095518285765, N0 := 53494194120213230989349182941625266235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (63977, 1), (517512338920016635494880571, 1)], hprime := hprime_6098, heq := rfl },
  { C := 3380195, D := 1824768, P := 2163571355173, Q := 2003898624000, lo := 1031243, hi := 2062482, k := 7091739465265, N0 := 53484307492587958718756522716603574735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4139, 1), (104629241, 1), (294979499, 1), (17361960977989, 1)], hprime := hprime_6099, heq := rfl },
  { C := 3380195, D := 1824768, P := 2163531363281, Q := 2003861583360, lo := 1031333, hi := 2062664, k := 7090983701165, N0 := 53482330276705949776077821097500702035, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (143276423, 1), (315901904988406265944967, 1)], hprime := hprime_6100, heq := rfl },
  { C := 3380195, D := 1824768, P := 2163351399767, Q := 2003694900480, lo := 1031742, hi := 2063482, k := 7087582762715, N0 := 53473433257514472268712964318381320485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (4507, 1), (82561, 1), (26237117, 1), (1189155970462231, 1)], hprime := hprime_6101, heq := rfl },
  { C := 3380195, D := 1824768, P := 2163291411929, Q := 2003639339520, lo := 1031879, hi := 2063755, k := 7086449116565, N0 := 53470467748915214700084424364193725035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (479, 1), (5177807, 1), (1622533776786257152703, 1)], hprime := hprime_6102, heq := rfl },
  { C := 3380195, D := 1824768, P := 2163271415983, Q := 2003620819200, lo := 1031924, hi := 2063846, k := 7086071234515, N0 := 53469479264322636429114882783781437485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (30109, 1), (6228047303, 1), (11824164257640160957, 1)], hprime := hprime_6103, heq := rfl },
  { C := 3380195, D := 1824768, P := 2163031464631, Q := 2003398575360, lo := 1032471, hi := 2064938, k := 7081536649915, N0 := 53457618161891493001839281587193513285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (66403, 1), (28091561, 1), (40978944392573700137, 1)], hprime := hprime_6104, heq := rfl },
  { C := 3380195, D := 1824768, P := 2162851501117, Q := 2003231892480, lo := 1032881, hi := 2065759, k := 7078135711465, N0 := 53448723198507118833971245293726611735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8831, 1), (1364569, 1), (7719915029, 1), (23824959059519, 1)], hprime := hprime_6105, heq := rfl },
  { C := 3380195, D := 1824768, P := 2162751521387, Q := 2003139290880, lo := 1033109, hi := 2066215, k := 7076246301215, N0 := 53443781871974682593521841650679829985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (587, 1), (96461, 1), (117732053, 1), (332449235137491809, 1)], hprime := hprime_6106, heq := rfl },
  { C := 3380195, D := 1824768, P := 2162731525441, Q := 2003120770560, lo := 1033154, hi := 2066306, k := 7075868419165, N0 := 53442793634078956723291918528545840035, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (149, 1), (362770330522761149663156224901, 1)], hprime := hprime_6107, heq := rfl },
  { C := 3380195, D := 1824768, P := 2162451582197, Q := 2002861486080, lo := 1033794, hi := 2067584, k := 7070578070465, N0 := 53428959262915442765171511045307804735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (25301, 1), (413263, 1), (7306800332424981125707, 1)], hprime := hprime_6108, heq := rfl },
  { C := 3380195, D := 1824768, P := 2162191634899, Q := 2002620721920, lo := 1034388, hi := 2068773, k := 7065665603815, N0 := 53416114664650291837438652646824277785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (719, 1), (1393043, 1), (14054123449, 1), (157357646894423, 1)], hprime := hprime_6109, heq := rfl },
  { C := 3380195, D := 1824768, P := 2162151643007, Q := 2002583681280, lo := 1034480, hi := 2068956, k := 7064909839715, N0 := 53414138709663306276318000925588259485, pe := [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (449, 1), (19972189099774163406021826313, 1)], hprime := hprime_6110, heq := rfl },
  { C := 3380195, D := 1824768, P := 2161891695709, Q := 2002342917120, lo := 1035075, hi := 2070147, k := 7059997373065, N0 := 53401295893097644909482386948003548535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (227, 1), (96220329479, 1), (7798812529840985021, 1)], hprime := hprime_6111, heq := rfl },
  { C := 3380195, D := 1824768, P := 1819741063703, Q := 1685441721600, lo := 10354350, hi := 20708697, k := 594057615515, N0 := 37835784451058465336644054497453680485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (109, 1), (496353376481687292792426127199, 1)], hprime := hprime_6112, heq := rfl },
  { C := 3380195, D := 1824768, P := 2161731728141, Q := 2002194754560, lo := 1035442, hi := 2070880, k := 7056974316665, N0 := 53393393388866248802277745173877062535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2777, 1), (5264821, 1), (151440057900188886771377, 1)], hprime := hprime_6113, heq := rfl },
  { C := 3380195, D := 1824768, P := 2161671740303, Q := 2002139193600, lo := 1035579, hi := 2071156, k := 7055840670515, N0 := 53390430100538662840305771344194145485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3133149416078569, 1), (706634841151710631, 1)], hprime := hprime_6114, heq := rfl },
  { C := 3380195, D := 1824768, P := 1819721067757, Q := 1685423201280, lo := 10360827, hi := 20721651, k := 593679733465, N0 := 37834952947896298069651725201464765735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (2237, 1), (1015592455607, 1), (4573445778021521, 1)], hprime := hprime_6115, heq := rfl },
  { C := 3380195, D := 1824768, P := 2161351805167, Q := 2001842868480, lo := 1036314, hi := 2072625, k := 7049794557715, N0 := 53374627284936780854693096313970485485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (839, 1), (1493, 1), (1766956347991245909591197957, 1)], hprime := hprime_6116, heq := rfl },
  { C := 3380195, D := 1824768, P := 2161291817329, Q := 2001787307520, lo := 1036452, hi := 2072901, k := 7048660911565, N0 := 53371664517413661072060317007319530035, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (29, 1), (53, 1), (641325519957208580709420852659, 1)], hprime := hprime_6117, heq := rfl },
  { C := 3380195, D := 1824768, P := 2161131849761, Q := 2001639144960, lo := 1036820, hi := 2073637, k := 7045637855165, N0 := 53363764206043175193652283751222356035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (13334472058027, 1), (165952333913134280467, 1)], hprime := hprime_6118, heq := rfl },
  { C := 3380195, D := 1824768, P := 2161051865977, Q := 2001565063680, lo := 1037004, hi := 2074005, k := 7044126326965, N0 := 53359814269644023277327927974976700235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (70444510015157, 1), (31410864568788591877, 1)], hprime := hprime_6119, heq := rfl },
  { C := 3380195, D := 1824768, P := 2160891898409, Q := 2001416901120, lo := 1037372, hi := 2074742, k := 7041103270565, N0 := 53351914835417901490438538126091251035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (13723, 1), (8004088800293, 1), (128292754858283, 1)], hprime := hprime_6120, heq := rfl },
  { C := 3380195, D := 1824768, P := 2160831910571, Q := 2001361340160, lo := 1037511, hi := 2075018, k := 7039969624415, N0 := 53348952698342293398584783768373722785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (20707, 1), (324847, 1), (328883880486923869968871, 1)], hprime := hprime_6121, heq := rfl },
  { C := 3380195, D := 1824768, P := 2160751926787, Q := 2001287258880, lo := 1037695, hi := 2075387, k := 7038458096215, N0 := 53345003310158369039459580121635394985, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (7753, 1), (7927, 1), (21347, 1), (42923, 1), (913550298817943, 1)], hprime := hprime_6122, heq := rfl },
  { C := 3380195, D := 1824768, P := 2160691938949, Q := 2001231697920, lo := 1037833, hi := 2075664, k := 7037324450065, N0 := 53342041364958090592625529009245431535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (14759, 1), (2360159098267, 1), (63501524710988953, 1)], hprime := hprime_6123, heq := rfl },
  { C := 3380195, D := 1824768, P := 2160631951111, Q := 2001176136960, lo := 1037972, hi := 2075941, k := 7036190803915, N0 := 53339079501990096279371350716281567285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1979, 1), (58824582725479496893546175959, 1)], hprime := hprime_6124, heq := rfl },
  { C := 3380195, D := 1824768, P := 2160591959219, Q := 2001139096320, lo := 1038064, hi := 2076125, k := 7035435039815, N0 := 53337104972362702366968494531764601785, pe := [(5, 1), (7, 3), (13, 2), (53, 1), (89, 1), (5791, 1), (6736885547520667793367593, 1)], hprime := hprime_6125, heq := rfl },
  { C := 3380195, D := 1824768, P := 2160471983543, Q := 2001027974400, lo := 1038341, hi := 2076679, k := 7033167747515, N0 := 53331181602766611652639586830016636485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2211535625244313151674874013270439, 1)], hprime := hprime_6126, heq := rfl },
  { C := 3380195, D := 1824768, P := 2160272024083, Q := 2000842771200, lo := 1038803, hi := 2077603, k := 7029388927015, N0 := 53321310051060097205023610166446464985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (41, 1), (53, 1), (1962451, 1), (280567691, 1), (5761615692785707, 1)], hprime := hprime_6127, heq := rfl },
  { C := 3380195, D := 1824768, P := 2160172044353, Q := 2000750169600, lo := 1039034, hi := 2078066, k := 7027499516765, N0 := 53316374617841357204465091915603459235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (1049, 1), (2664534653672844101812562671, 1)], hprime := hprime_6128, heq := rfl },
  { C := 3380195, D := 1824768, P := 61027706527, Q := 56523828480, lo := 1039582, hi := 2079161, k := 198431552515, N0 := 42553768438668453777581845340146685, pe := [(5, 1), (7, 1), (23, 1), (52861824147414228295132727130617, 1)], hprime := hprime_6129, heq := rfl },
  { C := 3380195, D := 1824768, P := 2159932093001, Q := 2000527925760, lo := 1039590, hi := 2079176, k := 7022964932165, N0 := 53304530510082268050363206733742703035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1217963, 1), (9258121879, 1), (11531105508692701, 1)], hprime := hprime_6130, heq := rfl },
  { C := 3380195, D := 1824768, P := 2159792121379, Q := 2000398283520, lo := 1039914, hi := 2079825, k := 7020319757815, N0 := 53297622054828009919699500654527883785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (51621763, 1), (86637202747, 1), (15941222310749, 1)], hprime := hprime_6131, heq := rfl },
  { C := 3380195, D := 1824768, P := 1819601092081, Q := 1685312079360, lo := 10399861, hi := 20799720, k := 591412441165, N0 := 37829964120798624112717452670858842035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (3319, 1), (4703, 1), (4444331, 1), (347353583, 1), (414656617, 1)], hprime := hprime_6132, heq := rfl },
  { C := 3380195, D := 1824768, P := 2159392202459, Q := 2000027877120, lo := 1040842, hi := 2081681, k := 7012762116815, N0 := 53277886078212939268056525010982804785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (55695021181, 1), (150829953336328848353, 1)], hprime := hprime_6133, heq := rfl },
  { C := 3380195, D := 1824768, P := 2159372206513, Q := 2000009356800, lo := 1040888, hi := 2081774, k := 7012384234765, N0 := 53276899375319850557984227851469333235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2089, 1), (152213, 1), (389047, 1), (17859093831601762291, 1)], hprime := hprime_6134, heq := rfl },
  { C := 3380195, D := 1824768, P := 2159152251107, Q := 1999805633280, lo := 1041400, hi := 2082796, k := 7008227532215, N0 := 53266046246532625060108026439279206985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 2), (7583, 1), (42283015740755562004084997, 1)], hprime := hprime_6135, heq := rfl },
  { C := 3380195, D := 1824768, P := 2159092263269, Q := 1999750072320, lo := 1041539, hi := 2083076, k := 7007093886065, N0 := 53263086494193256842070583844918555535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (1474769, 1), (22353228641711802462526583, 1)], hprime := hprime_6136, heq := rfl },
  { C := 3380195, D := 1824768, P := 2158952291647, Q := 1999620430080, lo := 1041865, hi := 2083727, k := 7004448711715, N0 := 53256180725193613741682723200289643485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (711089, 1), (3105694914987330452068480351, 1)], hprime := hprime_6137, heq := rfl },
  { C := 3380195, D := 1824768, P := 2158832315971, Q := 1999509308160, lo := 1042144, hi := 2084286, k := 7002181419415, N0 := 53250261850962388996386862960501767785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (20637196707738964578368395581337, 1)], hprime := hprime_6138, heq := rfl },
  { C := 3380195, D := 1824768, P := 2158772328133, Q := 1999453747200, lo := 1042284, hi := 2084566, k := 7001047773265, N0 := 53247302537195202824108742069746978735, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (131, 1), (337, 1), (1709, 1), (56835221, 1), (5658588867132613, 1)], hprime := hprime_6139, heq := rfl },
  { C := 3380195, D := 1824768, P := 2158652352457, Q := 1999342625280, lo := 1042564, hi := 2085125, k := 6998780480965, N0 := 53241384156357682880292118746515698235, pe := [(5, 1), (7, 1), (13, 1), (29, 2), (53, 2), (89, 1), (157, 1), (1123, 1), (3156609001685542913267, 1)], hprime := hprime_6140, heq := rfl },
  { C := 3380195, D := 1824768, P := 133668780341, Q := 123803951040, lo := 1042763, hi := 2085523, k := 433297970945, N0 := 204147420702998196134196896117401855, pe := [(5, 1), (7, 1), (23, 1), (4481, 1), (8231921501, 1), (6874986545083861231, 1)], hprime := hprime_6141, heq := rfl },
  { C := 3380195, D := 1824768, P := 2158552372727, Q := 1999250023680, lo := 1042797, hi := 2085591, k := 6996891070715, N0 := 53236452423591728890827877369847156485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (71213141898820475665430935597369, 1)], hprime := hprime_6142, heq := rfl },
  { C := 3380195, D := 1824768, P := 2158492384889, Q := 1999194462720, lo := 1042937, hi := 2085871, k := 6995757424565, N0 := 53233493493575202008589162969747497035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (9913740983749, 1), (31809884621942140963, 1)], hprime := hprime_6143, heq := rfl },
  { C := 3380195, D := 1824768, P := 2158192445699, Q := 1998916657920, lo := 1043638, hi := 2087273, k := 6990089193815, N0 := 53218700076976829601093683260640687785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (1123, 1), (14983, 1), (18725707801, 1), (20784056629423, 1)], hprime := hprime_6144, heq := rfl },
  { C := 3380195, D := 1824768, P := 2158132457861, Q := 1998861096960, lo := 1043778, hi := 2087553, k := 6988955547665, N0 := 53215741640354007520334205777097623535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (383, 1), (282991, 1), (20360172585071156494299653, 1)], hprime := hprime_6145, heq := rfl },
  { C := 3380195, D := 1824768, P := 2158072470023, Q := 1998805536000, lo := 1043918, hi := 2087834, k := 6987821901515, N0 := 53212783285963469573154601112980658485, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (5441958469, 1), (1997457041851057494977, 1)], hprime := hprime_6146, heq := rfl },
  { C := 3380195, D := 1824768, P := 2157992486239, Q := 1998731454720, lo := 1044106, hi := 2088208, k := 6986310373315, N0 := 53208838941359638740261597057709748285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (797, 1), (1301, 1), (20759, 1), (579079, 1), (13616744895714379, 1)], hprime := hprime_6147, heq := rfl },
  { C := 3380195, D := 1824768, P := 2157892506509, Q := 1998638853120, lo := 1044340, hi := 2088676, k := 6984420963065, N0 := 53203908716185560533095024037186358535, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (23, 1), (53, 1), (151, 1), (23539, 1), (103231, 1), (3458597, 1), (261550493389, 1)], hprime := hprime_6148, heq := rfl },
  { C := 3380195, D := 1824768, P := 2157832518671, Q := 1998583292160, lo := 1044480, hi := 2088957, k := 6983287316915, N0 := 53200950690724159120234910650773790285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (4337, 1), (16408958282535674105762155697, 1)], hprime := hprime_6149, heq := rfl },
  { C := 3380195, D := 1824768, P := 2157572571373, Q := 1998342528000, lo := 1045090, hi := 2090176, k := 6978374850265, N0 := 53188133530631147430319616334132029735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (40841, 1), (6890316071, 1), (71906056994314511, 1)], hprime := hprime_6150, heq := rfl },
  { C := 3380195, D := 1824768, P := 2157532579481, Q := 1998305487360, lo := 1045183, hi := 2090364, k := 6977619086165, N0 := 53186161796901414059632436010102437035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (733, 1), (2528243, 1), (163721911, 1), (30162320352761, 1)], hprime := hprime_6151, heq := rfl },
  { C := 3380195, D := 1824768, P := 1819441124513, Q := 1685163916800, lo := 10452375, hi := 20904748, k := 588389384765, N0 := 37823312863002604556857631284257783235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229727867, 1), (6827451419592876980070467, 1)], hprime := hprime_6152, heq := rfl },
  { C := 3380195, D := 1824768, P := 2157272632183, Q := 1998064723200, lo := 1045794, hi := 2091584, k := 6972706619515, N0 := 53173346418507891930614386114359492485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (571, 1), (113567, 1), (513211954349, 1), (66255464206823, 1)], hprime := hprime_6153, heq := rfl },
  { C := 3380195, D := 1824768, P := 2157232640291, Q := 1998027682560, lo := 1045888, hi := 2091772, k := 6971950855415, N0 := 53171374958885772338526781855083563785, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (1382750402617, 1), (7855083267402282209, 1)], hprime := hprime_6154, heq := rfl },
  { C := 3380195, D := 1824768, P := 2157092668669, Q := 1997898040320, lo := 1046217, hi := 2092430, k := 6969305681065, N0 := 53164475138021348233749721815609160535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (314946092461842648225761806910987, 1)], hprime := hprime_6155, heq := rfl },
  { C := 3380195, D := 1824768, P := 2156932701101, Q := 1997749877760, lo := 1046593, hi := 2093183, k := 6966282624665, N0 := 53156590176677233956917948185717170535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131436555043, 1), (16770796170082627962463, 1)], hprime := hprime_6156, heq := rfl },
  { C := 3380195, D := 1824768, P := 1791366816329, Q := 1659161387520, lo := 104682860, hi := 209365716, k := 57842986565, N0 := 36665073854646508456331818248633455035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (24925016981231672318998662997069, 1)], hprime := hprime_6157, heq := rfl },
  { C := 3380195, D := 1824768, P := 2156792729479, Q := 1997620235520, lo := 1046923, hi := 2093842, k := 6963637450315, N0 := 53149691315189458077239404372880591285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (743, 1), (448321, 1), (33586856446118054135549, 1)], hprime := hprime_6158, heq := rfl },
  { C := 3380195, D := 1824768, P := 2156492790289, Q := 1997342430720, lo := 1047630, hi := 2095257, k := 6957969219565, N0 := 53134909548164671260225907415804502035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (43159, 1), (198649823060207492123550343, 1)], hprime := hprime_6159, heq := rfl },
  { C := 3380195, D := 1824768, P := 2156452798397, Q := 1997305390080, lo := 1047724, hi := 2095446, k := 6957213455465, N0 := 53132938801222347492497200924888099735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (43, 1), (53, 1), (2696835862289927445905606876317, 1)], hprime := hprime_6160, heq := rfl },
  { C := 3380195, D := 1824768, P := 2156432802451, Q := 1997286869760, lo := 1047771, hi := 2095540, k := 6956835573415, N0 := 53131953441456566297562826482667581785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (1289, 1), (4524139, 1), (23131103, 1), (1256434824690011, 1)], hprime := hprime_6161, heq := rfl },
  { C := 3380195, D := 1824768, P := 2156372814613, Q := 1997231308800, lo := 1047913, hi := 2095823, k := 6955701927265, N0 := 53128997416980745468479618368956760735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (11183509940625186520275544818337, 1)], hprime := hprime_6162, heq := rfl },
  { C := 3380195, D := 1824768, P := 2156152859207, Q := 1997027585280, lo := 1048433, hi := 2096862, k := 6951545224715, N0 := 53118159364112277793580100518218154485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (167, 1), (811, 1), (419651, 1), (615580351, 1), (480589324037, 1)], hprime := hprime_6163, heq := rfl },
  { C := 3380195, D := 1824768, P := 2156092871369, Q := 1996972024320, lo := 1048575, hi := 2097146, k := 6950411578565, N0 := 53115203723387116254536298895162463035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (321403, 1), (369092959, 1), (18567177902642618917, 1)], hprime := hprime_6164, heq := rfl },
  { C := 3380195, D := 1824768, P := 2155732944341, Q := 1996638658560, lo := 1049427, hi := 2098850, k := 6943609701665, N0 := 53097471605914113825450818364776397535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (367, 1), (1621, 1), (58831, 1), (938980261077593869531, 1)], hprime := hprime_6165, heq := rfl },
  { C := 3380195, D := 1824768, P := 1819301152891, Q := 1685034274560, lo := 10498770, hi := 20997536, k := 585744210415, N0 := 37817493492119411558029545684300768785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (14569068404971, 1), (107640000760804395329, 1)], hprime := hprime_6166, heq := rfl },
  { C := 3380195, D := 1824768, P := 2155433005151, Q := 1996360853760, lo := 1050138, hi := 2100273, k := 6937941470915, N0 := 53082697102741092141326087123672404285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (883, 1), (2492900881593041090214245073973, 1)], hprime := hprime_6167, heq := rfl },
  { C := 3380195, D := 1824768, P := 2155293033529, Q := 1996231211520, lo := 1050470, hi := 2100937, k := 6935296296565, N0 := 53075803038136557387140124444024945035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (275885993, 1), (7977735917930629995710113, 1)], hprime := hprime_6168, heq := rfl },
  { C := 3380195, D := 1824768, P := 2155193053799, Q := 1996138609920, lo := 1050708, hi := 2101412, k := 6933406886315, N0 := 53070878980383789198464012880458995285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (46102841, 1), (47735483480304454794608399, 1)], hprime := hprime_6169, heq := rfl },
  { C := 3380195, D := 1824768, P := 2154873118663, Q := 1995842284800, lo := 1051469, hi := 2102934, k := 6927360773515, N0 := 53055123530577568154858081839668474485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (151, 1), (142211, 1), (244547, 1), (32227323193710528509, 1)], hprime := hprime_6170, heq := rfl },
  { C := 3380195, D := 1824768, P := 2154773138933, Q := 1995749683200, lo := 1051707, hi := 2103410, k := 6925471363265, N0 := 53050200432201448191280486502740348735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (396773297, 1), (29248610129, 1), (189562353914053, 1)], hprime := hprime_6171, heq := rfl },
  { C := 3380195, D := 1824768, P := 2154633167311, Q := 1995620040960, lo := 1052040, hi := 2104077, k := 6922826188915, N0 := 53043308478225539532311259521696102285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (1822621340201, 1), (4294776493990232639, 1)], hprime := hprime_6172, heq := rfl },
  { C := 3380195, D := 1824768, P := 2154593175419, Q := 1995583000320, lo := 1052135, hi := 2104268, k := 6922070424815, N0 := 53041339430750421191899924632252416785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (887, 1), (195971, 1), (436328709780397851903323, 1)], hprime := hprime_6173, heq := rfl },
  { C := 3380195, D := 1824768, P := 2154533187581, Q := 1995527439360, lo := 1052278, hi := 2104554, k := 6920936778665, N0 := 53038385928064647125932816314275304535, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (41947, 1), (1278846060773506738901998367, 1)], hprime := hprime_6174, heq := rfl },
  { C := 3380195, D := 1824768, P := 20895483253, Q := 19353384960, lo := 1052324, hi := 2104644, k := 67119004225, N0 := 4988715781432907323186765984253375, pe := [(5, 3), (7, 1), (13, 1), (23, 2), (43, 1), (103, 1), (187187138022575085905317, 1)], hprime := hprime_6175, heq := rfl },
  { C := 3380195, D := 1824768, P := 2154393215959, Q := 1995397797120, lo := 1052612, hi := 2105222, k := 6918291604315, N0 := 53031494741590057047042402314541317285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (1049, 1), (2156408257, 1), (14509930258919606389, 1)], hprime := hprime_6176, heq := rfl },
  { C := 3380195, D := 1824768, P := 2154273240283, Q := 1995286675200, lo := 1052899, hi := 2105795, k := 6916024312015, N0 := 53025588366666020605887210627520519985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (20201, 1), (108849230004504944273122115539, 1)], hprime := hprime_6177, heq := rfl },
  { C := 3380195, D := 1824768, P := 2154173260553, Q := 1995194073600, lo := 1053138, hi := 2106272, k := 6914134901765, N0 := 53020666638827969535307495614360714235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (83, 1), (1394203678680008365519412454257, 1)], hprime := hprime_6178, heq := rfl },
  { C := 3380195, D := 1824768, P := 2154153264607, Q := 1995175553280, lo := 1053185, hi := 2106368, k := 6913757019715, N0 := 53019682320671120699051510218204119485, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (3301, 1), (5597026578669859339302777781, 1)], hprime := hprime_6179, heq := rfl },
  { C := 3380195, D := 1824768, P := 1819201173161, Q := 1684941672960, lo := 10532166, hi := 21064329, k := 583854800165, N0 := 37813337072739030337466203463370851035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1381, 1), (10830091099, 1), (14977313191382858473, 1)], hprime := hprime_6180, heq := rfl },
  { C := 3380195, D := 1824768, P := 2154033288931, Q := 1995064431360, lo := 1053472, hi := 2106942, k := 6911489727415, N0 := 53013776603605357326535301086592115785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (2097475429524239, 1), (7034258546716169, 1)], hprime := hprime_6181, heq := rfl },
  { C := 3380195, D := 1824768, P := 2153993297039, Q := 1995027390720, lo := 1053568, hi := 2107133, k := 6910733963315, N0 := 53011808104345466543323118326655758285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3440634077869, 1), (638920561187144814811, 1)], hprime := hprime_6182, heq := rfl },
  { C := 3380195, D := 1824768, P := 2153733349741, Q := 1994786626560, lo := 1054190, hi := 2108377, k := 6905821496665, N0 := 52999013750005921232892552597518842535, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (67, 1), (83, 1), (281, 1), (491, 1), (911, 1), (64169012741199645401, 1)], hprime := hprime_6183, heq := rfl },
  { C := 3380195, D := 1824768, P := 2153553386227, Q := 1994619943680, lo := 1054621, hi := 2109240, k := 6902420558215, N0 := 52990157024633669179665377337188068985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4507, 1), (4673686159, 1), (104318380510076047703, 1)], hprime := hprime_6184, heq := rfl },
  { C := 3380195, D := 1824768, P := 2153493398389, Q := 1994564382720, lo := 1054765, hi := 2109528, k := 6901286912065, N0 := 52987204947307486762416064555930009535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (7157483, 1), (44587973, 1), (222097666970889821, 1)], hprime := hprime_6185, heq := rfl },
  { C := 3380195, D := 1824768, P := 2153453406497, Q := 1994527342080, lo := 1054861, hi := 2109719, k := 6900531147965, N0 := 52985236941441300780683118712550247235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (3353113, 1), (93609814597952271789906079, 1)], hprime := hprime_6186, heq := rfl },
  { C := 3380195, D := 1824768, P := 2153373422713, Q := 1994453260800, lo := 1055053, hi := 2110103, k := 6899019619765, N0 := 52981301039351974328657057451692188235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (195329, 1), (11247826948061372977894805641, 1)], hprime := hprime_6187, heq := rfl },
  { C := 3380195, D := 1824768, P := 2153153467307, Q := 1994249537280, lo := 1055581, hi := 2111160, k := 6894862917215, N0 := 52970478062402264476734223162405101985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6199, 1), (775002637, 1), (457216410365761595953, 1)], hprime := hprime_6188, heq := rfl },
  { C := 3380195, D := 1824768, P := 2153093479469, Q := 1994193976320, lo := 1055726, hi := 2111448, k := 6893729271065, N0 := 52967526533291309616684062510654370535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (958339, 1), (2291940105942616226881221631, 1)], hprime := hprime_6189, heq := rfl },
  { C := 3380195, D := 1824768, P := 2153073483523, Q := 1994175456000, lo := 1055774, hi := 2111544, k := 6893351389015, N0 := 52966542708528165581907314031054370985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (83233, 1), (10617251, 1), (9450417136376461991, 1)], hprime := hprime_6190, heq := rfl },
  { C := 3380195, D := 1824768, P := 2152853528117, Q := 1993971732480, lo := 1056303, hi := 2112602, k := 6889194686465, N0 := 52955721239170331512282148097912436735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (197, 1), (277, 1), (51461, 1), (26965185156990621768749, 1)], hprime := hprime_6191, heq := rfl },
  { C := 3380195, D := 1824768, P := 2152733552441, Q := 1993860610560, lo := 1056592, hi := 2113180, k := 6886927394165, N0 := 52949819085503547261560427808098065035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (355646479674047, 1), (31989053560138679, 1)], hprime := hprime_6192, heq := rfl },
  { C := 3380195, D := 1824768, P := 2152653568657, Q := 1993786529280, lo := 1056784, hi := 2113566, k := 6885415865965, N0 := 52945884499130766946812331658057593235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (66656207, 1), (1733607366474300965091733, 1)], hprime := hprime_6193, heq := rfl },
  { C := 3380195, D := 1824768, P := 2152533592981, Q := 1993675407360, lo := 1057073, hi := 2114144, k := 6883148573665, N0 := 52939982893679210253289763497750549535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (206243771, 1), (818789636776320796224283, 1)], hprime := hprime_6194, heq := rfl },
  { C := 3380195, D := 1824768, P := 2152353629467, Q := 1993508724480, lo := 1057508, hi := 2115012, k := 6879747635215, N0 := 52931131102244006214854957402985727985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1789, 1), (34939, 1), (1132769124943660867704539, 1)], hprime := hprime_6195, heq := rfl },
  { C := 3380195, D := 1824768, P := 2152293641629, Q := 1993453163520, lo := 1057652, hi := 2115302, k := 6878613989065, N0 := 52928180669563506469203101010249652535, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (16181132699, 1), (2559262956709211323547, 1)], hprime := hprime_6196, heq := rfl },
  { C := 3380195, D := 1824768, P := 1819061201539, Q := 1684812030720, lo := 10579285, hi := 21158568, k := 581209625815, N0 := 37807518469357155918716930844724095785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (5297, 1), (12409, 1), (123417461, 1), (27608925290437529, 1)], hprime := hprime_6197, heq := rfl },
  { C := 3380195, D := 1824768, P := 2152173665953, Q := 1993342041600, lo := 1057942, hi := 2115881, k := 6876346696765, N0 := 52922280050899359378639006683055799235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11628009078193, 1), (188732163420077049473, 1)], hprime := hprime_6198, heq := rfl },
  { C := 3380195, D := 1824768, P := 2152053690277, Q := 1993230919680, lo := 1058232, hi := 2116461, k := 6874079404465, N0 := 52916379761164348822394403633566342735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (3407, 1), (16057, 1), (5730180169426663068415573, 1)], hprime := hprime_6199, heq := rfl },
  { C := 3380195, D := 1824768, P := 2151953710547, Q := 1993138318080, lo := 1058474, hi := 2116945, k := 6872189994215, N0 := 52911463104317152655906845818349320985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (8233, 1), (1206291781, 1), (625860171699158831, 1)], hprime := hprime_6200, heq := rfl },
  { C := 3380195, D := 1824768, P := 2151533795681, Q := 1992749391360, lo := 1059491, hi := 2118978, k := 6864254471165, N0 := 52890815639938214141915245183696172035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (521, 1), (9001, 1), (210943, 1), (24912045493611384727, 1)], hprime := hprime_6201, heq := rfl },
  { C := 3380195, D := 1824768, P := 2151473807843, Q := 1992693830400, lo := 1059636, hi := 2119269, k := 6863120825015, N0 := 52887866331098930888521650656450118985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (90071, 1), (155090124063710780100410537, 1)], hprime := hprime_6202, heq := rfl },
  { C := 3380195, D := 1824768, P := 2151393824059, Q := 1992619749120, lo := 1059830, hi := 2119657, k := 6861609296815, N0 := 52883934047230106314009993450340424785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (63928159, 1), (34303962653130859230781301, 1)], hprime := hprime_6203, heq := rfl },
  { C := 3380195, D := 1824768, P := 2151353832167, Q := 1992582708480, lo := 1059927, hi := 2119852, k := 6860853532715, N0 := 52881967960117216782474080060236310485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (257, 1), (309193, 1), (3942389468377292560062377, 1)], hprime := hprime_6204, heq := rfl },
  { C := 3380195, D := 1824768, P := 2151173868653, Q := 1992416025600, lo := 1060364, hi := 2120725, k := 6857452594265, N0 := 52873121020386776625251770311611341735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (6623990285770258275928819210519, 1)], hprime := hprime_6205, heq := rfl },
  { C := 3380195, D := 1824768, P := 2151093884869, Q := 1992341944320, lo := 1060559, hi := 2121114, k := 6855941066065, N0 := 52869189284733179607939265235008975535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (191, 1), (48752707, 1), (13849508494424470553321, 1)], hprime := hprime_6206, heq := rfl },
  { C := 3380195, D := 1824768, P := 2150993905139, Q := 1992249342720, lo := 1060802, hi := 2121600, k := 6854051655815, N0 := 52864274820746893670248315937821265785, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (2081, 1), (8597, 1), (232109, 1), (37759511, 1), (607868764931, 1)], hprime := hprime_6207, heq := rfl },
  { C := 3380195, D := 1824768, P := 2150973909193, Q := 1992230822400, lo := 1060850, hi := 2121697, k := 6853673773765, N0 := 52863291955360397860570083684859090235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (557, 1), (1603793, 1), (188764393545139895301953, 1)], hprime := hprime_6208, heq := rfl },
  { C := 3380195, D := 1824768, P := 2150793945679, Q := 1992064139520, lo := 1061288, hi := 2122573, k := 6850272835315, N0 := 52854446578043356241365357505330006285, pe := [(5, 1), (7, 4), (13, 1), (53, 1), (6389989485276557631872708759513, 1)], hprime := hprime_6209, heq := rfl },
  { C := 3380195, D := 1824768, P := 1788607375781, Q := 1656605583360, lo := 1061556071, hi := 2123112138, k := 5695263665, N0 := 36552201999614705678989598479109139535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (83, 1), (91249, 1), (4320865273, 1), (3562919380184123, 1)], hprime := hprime_6210, heq := rfl },
  { C := 3380195, D := 1824768, P := 1818941225863, Q := 1684700908800, lo := 10620016, hi := 21240029, k := 578942333515, N0 := 37802531451369732900539860341492354485, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (84263, 1), (1167473, 1), (692822556069655711207, 1)], hprime := hprime_6211, heq := rfl },
  { C := 3380195, D := 1824768, P := 2150434018651, Q := 1991730773760, lo := 1062165, hi := 2124327, k := 6843470958415, N0 := 52836758043680944609612471270776516785, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (43, 1), (53, 1), (661, 1), (44729, 1), (42034504801977254254397, 1)], hprime := hprime_6212, heq := rfl },
  { C := 3380195, D := 1824768, P := 2150334038921, Q := 1991638172160, lo := 1062409, hi := 2124815, k := 6841581548165, N0 := 52831845087286534454219190329733959035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (487, 1), (4013, 1), (392065601, 1), (2859246848180336539, 1)], hprime := hprime_6213, heq := rfl },
  { C := 3380195, D := 1824768, P := 2150194067299, Q := 1991508529920, lo := 1062751, hi := 2125499, k := 6838936373815, N0 := 52824967332085019526708003502929507785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (168503380698527949494275836944543, 1)], hprime := hprime_6214, heq := rfl },
  { C := 3380195, D := 1824768, P := 2150074091623, Q := 1991397408000, lo := 1063044, hi := 2126085, k := 6836669081515, N0 := 52819072469680761786735006535562598485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (53, 1), (4813, 1), (24413, 1), (47674893773112290075641, 1)], hprime := hprime_6215, heq := rfl },
  { C := 3380195, D := 1824768, P := 1818901233971, Q := 1684663868160, lo := 10633664, hi := 21267325, k := 578186569415, N0 := 37800869185135955568774057124349417785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (19749887, 1), (891784455511225898496613, 1)], hprime := hprime_6216, heq := rfl },
  { C := 3380195, D := 1824768, P := 2149494209189, Q := 1990860318720, lo := 1064464, hi := 2128924, k := 6825710502065, N0 := 52790585271713982464841682955372019535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2870818427051, 1), (762541501873822942559, 1)], hprime := hprime_6217, heq := rfl },
  { C := 3380195, D := 1824768, P := 2149434221351, Q := 1990804757760, lo := 1064611, hi := 2129218, k := 6824576855915, N0 := 52787638758772359753163764288613339285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4591, 1), (1896887, 1), (163620575947, 1), (1536237279341, 1)], hprime := hprime_6218, heq := rfl },
  { C := 3380195, D := 1824768, P := 2149234261891, Q := 1990619554560, lo := 1065101, hi := 2130200, k := 6820798035415, N0 := 52777817642866780567869783539717343785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (157, 1), (733687142933833996598873101973, 1)], hprime := hprime_6219, heq := rfl },
  { C := 3380195, D := 1824768, P := 2148994310539, Q := 1990397310720, lo := 1065691, hi := 2131379, k := 6816263450815, N0 := 52766033509853586171355141325958270785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (659, 1), (2455729, 1), (45645553, 1), (29621214169669273, 1)], hprime := hprime_6220, heq := rfl },
  { C := 3380195, D := 1824768, P := 2148954318647, Q := 1990360270080, lo := 1065789, hi := 2131576, k := 6815507686715, N0 := 52764069615601606868615836453883468485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (128681017, 1), (17003429842682070387702367, 1)], hprime := hprime_6221, heq := rfl },
  { C := 3380195, D := 1824768, P := 1818821250187, Q := 1684589786880, lo := 10661067, hi := 21322131, k := 576675041215, N0 := 37797544762311446416682281115965009985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (191, 1), (278948407, 1), (482268877073138546527, 1)], hprime := hprime_6222, heq := rfl },
  { C := 3380195, D := 1824768, P := 2148694371349, Q := 1990119505920, lo := 1066429, hi := 2132855, k := 6810595220065, N0 := 52751305193813486181258976995846661535, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (8623, 1), (198959, 1), (7919505992549278132517, 1)], hprime := hprime_6223, heq := rfl },
  { C := 3380195, D := 1824768, P := 2148474415943, Q := 1989915782400, lo := 1066971, hi := 2133939, k := 6806438517515, N0 := 52740505735297038533179769062423946485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1900711, 1), (405163981, 1), (149470850241229591, 1)], hprime := hprime_6224, heq := rfl },
  { C := 3380195, D := 1824768, P := 2148394432159, Q := 1989841701120, lo := 1067168, hi := 2134334, k := 6804926989315, N0 := 52736578933580489530659633151387532285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (367, 1), (10267, 1), (23719, 1), (24469138868798219020949, 1)], hprime := hprime_6225, heq := rfl },
  { C := 3380195, D := 1824768, P := 2148234464591, Q := 1989693538560, lo := 1067563, hi := 2135123, k := 6801903932915, N0 := 52728725768719573571378683032920566285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (381347, 1), (254531311, 1), (979423737604123549, 1)], hprime := hprime_6226, heq := rfl },
  { C := 3380195, D := 1824768, P := 1791306828491, Q := 1659105826560, lo := 106771943, hi := 213543883, k := 56709340415, N0 := 36662618268441163216494631555686998785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1520324207689867850569961913982459, 1)], hprime := hprime_6227, heq := rfl },
  { C := 3380195, D := 1824768, P := 2148094492969, Q := 1989563896320, lo := 1067909, hi := 2135815, k := 6799258758565, N0 := 52721854729154596219557109792580883035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (379, 1), (433123, 1), (700969878774477406492883, 1)], hprime := hprime_6228, heq := rfl },
  { C := 3380195, D := 1824768, P := 2148054501077, Q := 1989526855680, lo := 1068008, hi := 2136012, k := 6798502994465, N0 := 52719891657225458252616533114767072735, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (383, 1), (297379234646971, 1), (362161232825341, 1)], hprime := hprime_6229, heq := rfl },
  { C := 3380195, D := 1824768, P := 1818761262349, Q := 1684534225920, lo := 10681714, hi := 21363425, k := 575541395065, N0 := 37795051541130729375123300732340486535, pe := [(5, 1), (7, 1), (13, 3), (31, 1), (53, 1), (3571, 1), (53713301, 1), (1559651559703497061, 1)], hprime := hprime_6230, heq := rfl },
  { C := 3380195, D := 1824768, P := 2147874537563, Q := 1989360172800, lo := 1068453, hi := 2136902, k := 6795102056015, N0 := 52711058285821900136073238571448471985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (569, 1), (5601137651, 1), (685844968966087724881, 1)], hprime := hprime_6231, heq := rfl },
  { C := 3380195, D := 1824768, P := 2147734565941, Q := 1989230530560, lo := 1068799, hi := 2137595, k := 6792456881665, N0 := 52704188397508900654369884803074177535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2551, 1), (23605243, 1), (36294342188598646758713, 1)], hprime := hprime_6232, heq := rfl },
  { C := 3380195, D := 1824768, P := 2147674578103, Q := 1989174969600, lo := 1068948, hi := 2137892, k := 6791323235515, N0 := 52701244296714279194368235506147740485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1091, 1), (6143, 1), (129971, 1), (3751444777, 1), (668780064409, 1)], hprime := hprime_6233, heq := rfl },
  { C := 3380195, D := 1824768, P := 2147634586211, Q := 1989137928960, lo := 1069047, hi := 2138090, k := 6790567471415, N0 := 52699281608535800517467065318989059785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (113, 1), (10139, 1), (46359626177, 1), (1418750210410189, 1)], hprime := hprime_6234, heq := rfl },
  { C := 3380195, D := 1824768, P := 2147454622697, Q := 1988971246080, lo := 1069493, hi := 2138983, k := 6787166532965, N0 := 52690449964010209206101099983618542235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2184965787435629658142280737450489, 1)], hprime := hprime_6235, heq := rfl },
  { C := 3380195, D := 1824768, P := 2147434626751, Q := 1988952725760, lo := 1069542, hi := 2139082, k := 6786788650915, N0 := 52689468715858634690160366512702984285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (347, 1), (5233, 1), (5711, 1), (330749, 1), (91001301513037033, 1)], hprime := hprime_6236, heq := rfl },
  { C := 3380195, D := 1824768, P := 2147394634859, Q := 1988915685120, lo := 1069642, hi := 2139280, k := 6786032886815, N0 := 52687506246966247036138857177347234785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (370957633, 1), (195819510433, 1), (970238292901, 1)], hprime := hprime_6237, heq := rfl },
  { C := 3380195, D := 1824768, P := 2147274659183, Q := 1988804563200, lo := 1069939, hi := 2139876, k := 6783765594515, N0 := 52681619059575175096953990023082917485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (29317978141, 1), (390125612411179211669, 1)], hprime := hprime_6238, heq := rfl },
  { C := 3380195, D := 1824768, P := 2147194675399, Q := 1988730481920, lo := 1070138, hi := 2140273, k := 6782254066315, N0 := 52677694450719536323230462630075815285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (35759, 1), (66809, 1), (21139051463, 1), (43254735440503, 1)], hprime := hprime_6239, heq := rfl },
  { C := 3380195, D := 1824768, P := 2147154683507, Q := 1988693441280, lo := 1070237, hi := 2140471, k := 6781498302215, N0 := 52675732201113239692088614146522996985, pe := [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (983, 1), (214129, 1), (36158666978748980338171, 1)], hprime := hprime_6240, heq := rfl },
  { C := 3380195, D := 1824768, P := 2146974719993, Q := 1988526758400, lo := 1070684, hi := 2141366, k := 6778097363765, N0 := 52666902530162467586639596477378860235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3037, 1), (6981671, 1), (14292917759, 1), (7206517484773, 1)], hprime := hprime_6241, heq := rfl },
  { C := 3380195, D := 1824768, P := 2146894736209, Q := 1988452677120, lo := 1070883, hi := 2141764, k := 6776585835565, N0 := 52662978469522056370115221213879086035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (161172019877623, 1), (13549663285814097383, 1)], hprime := hprime_6242, heq := rfl },
  { C := 3380195, D := 1824768, P := 2146854744317, Q := 1988415636480, lo := 1070983, hi := 2141963, k := 6775830071465, N0 := 52661016494023373517572948795079931735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (677, 1), (7457, 1), (291043, 1), (64619585133991568309, 1)], hprime := hprime_6243, heq := rfl },
  { C := 3380195, D := 1824768, P := 2146794756479, Q := 1988360075520, lo := 1071132, hi := 2142261, k := 6774696425315, N0 := 52658073599302252683409434183069616285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (15204297545083, 1), (4952372951701524737, 1)], hprime := hprime_6244, heq := rfl },
  { C := 3380195, D := 1824768, P := 1818661282619, Q := 1684441624320, lo := 10716307, hi := 21432610, k := 573651984815, N0 := 37790896355234610158258050802802056785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (948407, 1), (175871497, 1), (9395279743458945221, 1)], hprime := hprime_6245, heq := rfl },
  { C := 3380195, D := 1824768, P := 2146474821343, Q := 1988063750400, lo := 1071929, hi := 2143855, k := 6768650312515, N0 := 52642379549601518046108541647099831485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (715300259, 1), (105235402300573035081449, 1)], hprime := hprime_6246, heq := rfl },
  { C := 3380195, D := 1824768, P := 2146294857829, Q := 1987897067520, lo := 1072378, hi := 2144753, k := 6765249374065, N0 := 52633552674548406482375199838443067535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (23677, 1), (7090965827177130067264008509, 1)], hprime := hprime_6247, heq := rfl },
  { C := 3380195, D := 1824768, P := 2146234869991, Q := 1987841506560, lo := 1072528, hi := 2145053, k := 6764115727915, N0 := 52630610547328604228290498207743011285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1871, 1), (3253, 1), (18427, 1), (19459812671412914450959, 1)], hprime := hprime_6248, heq := rfl },
  { C := 3380195, D := 1824768, P := 2146194878099, Q := 1987804465920, lo := 1072628, hi := 2145252, k := 6763359963815, N0 := 52628649174866671688667293131401917785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (89, 1), (397, 1), (8931353, 1), (1251427439, 1), (290855924651, 1)], hprime := hprime_6249, heq := rfl },
  { C := 3380195, D := 1824768, P := 2146134890261, Q := 1987748904960, lo := 1072778, hi := 2145552, k := 6762226317665, N0 := 52625707184700676323882379533078693535, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (167, 1), (336773, 1), (902377974299021545011493, 1)], hprime := hprime_6250, heq := rfl },
  { C := 3380195, D := 1824768, P := 2146074902423, Q := 1987693344000, lo := 1072927, hi := 2145852, k := 6761092671515, N0 := 52622765276766965092677338754181568485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (25463, 1), (15144409245863, 1), (5658801927707431, 1)], hprime := hprime_6251, heq := rfl },
  { C := 3380195, D := 1824768, P := 2145954926747, Q := 1987582222080, lo := 1073227, hi := 2146452, k := 6758825379215, N0 := 52616881707596395031006875654665615985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (55259, 1), (2264053601, 1), (2272955239, 1), (7672859239, 1)], hprime := hprime_6252, heq := rfl },
  { C := 3380195, D := 1824768, P := 2145874942963, Q := 1987508140800, lo := 1073427, hi := 2146852, k := 6757313851015, N0 := 52612959510887757508959617631490756985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (5281, 1), (60457, 1), (82331231748840631558249, 1)], hprime := hprime_6253, heq := rfl },
  { C := 3380195, D := 1824768, P := 2145634991611, Q := 1987285896960, lo := 1074028, hi := 2148053, k := 6752779266415, N0 := 52601193797906209034336486969177904785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2099, 1), (697009, 1), (51411409663817195959181, 1)], hprime := hprime_6254, heq := rfl },
  { C := 3380195, D := 1824768, P := 2145594999719, Q := 1987248856320, lo := 1074128, hi := 2148254, k := 6752023502315, N0 := 52599232973659504051912434022344139285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1083769415011, 1), (2012589739266028497469, 1)], hprime := hprime_6255, heq := rfl },
  { C := 3380195, D := 1824768, P := 2145455028097, Q := 1987119214080, lo := 1074479, hi := 2148955, k := 6749378327965, N0 := 52592370376609031080957803576417307235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2180898626440349619778469980361489, 1)], hprime := hprime_6256, heq := rfl },
  { C := 3380195, D := 1824768, P := 2145175084853, Q := 1986859929600, lo := 1075182, hi := 2150360, k := 6744087979265, N0 := 52578646525635392654186465401856596735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2180329526254836933617518780918789, 1)], hprime := hprime_6257, heq := rfl },
  { C := 3380195, D := 1824768, P := 2145155088907, Q := 1986841409280, lo := 1075232, hi := 2150461, k := 6743710097215, N0 := 52577666319092750496924120977004961985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (36399175955610073, 1), (59899402166197043, 1)], hprime := hprime_6258, heq := rfl },
  { C := 3380195, D := 1824768, P := 2144975125393, Q := 1986674726400, lo := 1075684, hi := 2151365, k := 6740309158765, N0 := 52568844871370391749462385250470745235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (197, 1), (311, 1), (1066889, 1), (1281407, 1), (1530943988365837, 1)], hprime := hprime_6259, heq := rfl },
  { C := 3380195, D := 1824768, P := 1818541306943, Q := 1684330502400, lo := 10758120, hi := 21516237, k := 571384692515, N0 := 37785910433677642254479284558584971485, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (313933, 1), (116074600794449496115913281, 1)], hprime := hprime_6260, heq := rfl },
  { C := 3380195, D := 1824768, P := 2144875145663, Q := 1986582124800, lo := 1075936, hi := 2151868, k := 6738419748515, N0 := 52563944386872408520349815255719899485, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (6949639, 1), (5917831096313036114885717, 1)], hprime := hprime_6261, heq := rfl },
  { C := 3380195, D := 1824768, P := 2144755169987, Q := 1986471002880, lo := 1076238, hi := 2152472, k := 6736152456215, N0 := 52558064106993203801874264933247914985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2393, 1), (5089729, 1), (5186303, 1), (34502999370606229, 1)], hprime := hprime_6262, heq := rfl },
  { C := 3380195, D := 1824768, P := 2144735174041, Q := 1986452482560, lo := 1076288, hi := 2152573, k := 6735774574165, N0 := 52557084092325891289631623753723845035, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (227, 1), (28081, 1), (906910059322902717727691, 1)], hprime := hprime_6263, heq := rfl },
  { C := 3380195, D := 1824768, P := 1818521310997, Q := 1684311982080, lo := 10765121, hi := 21530239, k := 571006810465, N0 := 37785079478730702544686107392103384735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1566870390990284161090031407509989, 1)], hprime := hprime_6264, heq := rfl },
  { C := 3380195, D := 1824768, P := 2144635194311, Q := 1986359880960, lo := 1076540, hi := 2153077, k := 6733885163915, N0 := 52552184156043135617718205888480327285, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (459937, 1), (9991123, 1), (3985142811409345211, 1)], hprime := hprime_6265, heq := rfl },
  { C := 3380195, D := 1824768, P := 2144555210527, Q := 1986285799680, lo := 1076741, hi := 2153480, k := 6732373635715, N0 := 52548264371481499347347217235137711485, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (197, 1), (331, 1), (8867, 1), (23909, 1), (236219, 1), (29013231735907, 1)], hprime := hprime_6266, heq := rfl },
  { C := 3380195, D := 1824768, P := 2144395242959, Q := 1986137637120, lo := 1077145, hi := 2154286, k := 6729350579315, N0 := 52540425240930408852364561632058342285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2178744567320356991597120532119359, 1)], hprime := hprime_6267, heq := rfl },
  { C := 3380195, D := 1824768, P := 2144375247013, Q := 1986119116800, lo := 1077195, hi := 2154387, k := 6728972697265, N0 := 52539445390727664607281666091386470735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7088047, 1), (271155347, 1), (1133583344493228121, 1)], hprime := hprime_6268, heq := rfl },
  { C := 3380195, D := 1824768, P := 2144255271337, Q := 1986007994880, lo := 1077498, hi := 2154993, k := 6726705404965, N0 := 52533566481386528781803996092682806235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (44313806947, 1), (257381419055580457357, 1)], hprime := hprime_6269, heq := rfl },
  { C := 3380195, D := 1824768, P := 2144195283499, Q := 1985952433920, lo := 1077649, hi := 2155296, k := 6725571758815, N0 := 52530627150064387069434970322470122785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (449, 1), (156501060451289349620535549061, 1)], hprime := hprime_6270, heq := rfl },
  { C := 3380195, D := 1824768, P := 2144135295661, Q := 1985896872960, lo := 1077801, hi := 2155599, k := 6724438112665, N0 := 52527687900974529490645817371683538535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (479, 1), (4547424584008734200349648311971, 1)], hprime := hprime_6271, heq := rfl },
  { C := 3380195, D := 1824768, P := 2144075307823, Q := 1985841312000, lo := 1077952, hi := 2155902, k := 6723304466515, N0 := 52524748734116956045436537240323053485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (497705034412919, 1), (625182256232809183, 1)], hprime := hprime_6272, heq := rfl },
  { C := 3380195, D := 1824768, P := 2143955332147, Q := 1985730190080, lo := 1078256, hi := 2156509, k := 6721037174215, N0 := 52518870647098661555757595435880380985, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (1338222887, 1), (6360646939, 1), (1157726823563, 1)], hprime := hprime_6273, heq := rfl },
  { C := 3380195, D := 1824768, P := 2143895344309, Q := 1985674629120, lo := 1078408, hi := 2156812, k := 6719903528065, N0 := 52515931726937940511287933762798193535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2938880774299, 1), (25551937887605195179, 1)], hprime := hprime_6274, heq := rfl },
  { C := 3380195, D := 1824768, P := 2143555413227, Q := 1985359783680, lo := 1079268, hi := 2158534, k := 6713479533215, N0 := 52499279399303666004690781982269893985, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (3313, 1), (627927557, 1), (24336977571740484653, 1)], hprime := hprime_6275, heq := rfl },
  { C := 3380195, D := 1824768, P := 2143475429443, Q := 1985285702400, lo := 1079471, hi := 2158939, k := 6711968005015, N0 := 52495361588316848940236740995153658985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1283, 1), (28275077, 1), (60007179270425759592029, 1)], hprime := hprime_6276, heq := rfl },
  { C := 3380195, D := 1824768, P := 2143375449713, Q := 1985193100800, lo := 1079725, hi := 2159446, k := 6710078594765, N0 := 52490464530164037943618871809823613235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (167, 1), (18223, 1), (4152311, 1), (437850067, 1), (56200925731, 1)], hprime := hprime_6277, heq := rfl },
  { C := 3380195, D := 1824768, P := 2143295465929, Q := 1985119019520, lo := 1079928, hi := 2159852, k := 6708567066565, N0 := 52486547048106357413484322100411775035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1307, 1), (720439, 1), (2311468258708646631343933, 1)], hprime := hprime_6278, heq := rfl },
  { C := 3380195, D := 1824768, P := 2143195486199, Q := 1985026417920, lo := 1080181, hi := 2160360, k := 6706677656315, N0 := 52481650401114967084765817012212225285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (349, 1), (47601813124990795089102061361, 1)], hprime := hprime_6279, heq := rfl },
  { C := 3380195, D := 1824768, P := 2143075510523, Q := 1984915296000, lo := 1080486, hi := 2160969, k := 6704410364015, N0 := 52475774726243673846763144577601795985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (7096841287, 1), (12004374803, 1), (105986343839, 1)], hprime := hprime_6280, heq := rfl },
  { C := 3380195, D := 1824768, P := 2142655595657, Q := 1984526369280, lo := 1081555, hi := 2163106, k := 6696474840965, N0 := 52455212454511097721519784868387418235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (61, 1), (2743015090026070315212483315073, 1)], hprime := hprime_6281, heq := rfl },
  { C := 3380195, D := 1824768, P := 2142535619981, Q := 1984415247360, lo := 1081860, hi := 2163718, k := 6694207548665, N0 := 52449338259820918887954823183446774535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (151, 2), (11827, 1), (163601, 1), (7042717393045433081, 1)], hprime := hprime_6282, heq := rfl },
  { C := 3380195, D := 1824768, P := 1818361343429, Q := 1684163819520, lo := 10821466, hi := 21642929, k := 567983754065, N0 := 37778432168084321400660181337955087535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (162642444480541, 1), (1376019952006584607, 1)], hprime := hprime_6283, heq := rfl },
  { C := 3380195, D := 1824768, P := 2142395648359, Q := 1984285605120, lo := 1082217, hi := 2164432, k := 6691562374315, N0 := 52442485448412257813005058249225747285, pe := [(5, 1), (7, 2), (13, 2), (19, 1), (53, 1), (189516001, 1), (6636744875023091252471, 1)], hprime := hprime_6284, heq := rfl },
  { C := 3380195, D := 1824768, P := 2142155697007, Q := 1984063361280, lo := 1082830, hi := 2165657, k := 6687027789715, N0 := 52430738813320628328912421693767909485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (37277, 1), (2011220836246425885387105383, 1)], hprime := hprime_6285, heq := rfl },
  { C := 3380195, D := 1824768, P := 1818341347483, Q := 1684145299200, lo := 10828551, hi := 21657099, k := 567605872015, N0 := 37777601295369665824446876990899599985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1566560285936954834105199128795339, 1)], hprime := hprime_6286, heq := rfl },
  { C := 3380195, D := 1824768, P := 2141995729439, Q := 1983915198720, lo := 1083239, hi := 2166475, k := 6684004733315, N0 := 52422908454213178749116200162805788285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (96851969, 1), (3472018763669, 1), (6464624860819, 1)], hprime := hprime_6287, heq := rfl },
  { C := 3380195, D := 1824768, P := 2141935741601, Q := 1983859637760, lo := 1083392, hi := 2166781, k := 6682871087165, N0 := 52419972220307072734922383924309508035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (743, 1), (2925638796173621447417440596263, 1)], hprime := hprime_6288, heq := rfl },
  { C := 3380195, D := 1824768, P := 2141755778087, Q := 1983692954880, lo := 1083853, hi := 2167703, k := 6679470148715, N0 := 52411164011982459493820172125377262485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (3761, 1), (348750881, 1), (1587164147, 1), (3768914441, 1)], hprime := hprime_6289, heq := rfl },
  { C := 3380195, D := 1824768, P := 2141695790249, Q := 1983637393920, lo := 1084006, hi := 2168010, k := 6678336502565, N0 := 52408228107005490013945847164585379035, pe := [(5, 1), (7, 2), (13, 1), (53, 2), (5857850730635995649098948844579, 1)], hprime := hprime_6290, heq := rfl },
  { C := 3380195, D := 1824768, P := 2141675794303, Q := 1983618873600, lo := 1084058, hi := 2168112, k := 6677958620515, N0 := 52407249490287007772561043915304995485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (253146480401, 1), (128131940830052000917, 1)], hprime := hprime_6291, heq := rfl },
  { C := 3380195, D := 1824768, P := 2141455838897, Q := 1983415150080, lo := 1084621, hi := 2169240, k := 6673801917965, N0 := 52396485309420453430247275515678837235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (971, 1), (1951, 1), (1836091, 1), (327226181, 1), (1908956995579, 1)], hprime := hprime_6292, heq := rfl },
  { C := 3380195, D := 1824768, P := 2141335863221, Q := 1983304028160, lo := 1084929, hi := 2169855, k := 6671534625665, N0 := 52390614404021639939877226607782161535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (311, 1), (743, 1), (65123, 1), (142494887, 1), (44050973086871, 1)], hprime := hprime_6293, heq := rfl },
  { C := 3380195, D := 1824768, P := 2141195891599, Q := 1983174385920, lo := 1085289, hi := 2170574, k := 6668889451315, N0 := 52383765430119571765321526580112430285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (14464057, 1), (4844596692144047113729577, 1)], hprime := hprime_6294, heq := rfl },
  { C := 3380195, D := 1824768, P := 2141035924031, Q := 1983026223360, lo := 1085700, hi := 2171396, k := 6665866394915, N0 := 52375938579589578551599878677997208285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (28687, 1), (89021, 1), (791419, 1), (5454993681356419, 1)], hprime := hprime_6295, heq := rfl },
  { C := 3380195, D := 1824768, P := 2140975936193, Q := 1982970662400, lo := 1085854, hi := 2171705, k := 6664732748765, N0 := 52373003661400018674684027550318515235, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (50507021743101146805938625047923, 1)], hprime := hprime_6296, heq := rfl },
  { C := 3380195, D := 1824768, P := 2140895952409, Q := 1982896581120, lo := 1086060, hi := 2172116, k := 6663221220565, N0 := 52369090565064158602142694876965301035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (83, 1), (14293, 1), (107680573110781369871578583, 1)], hprime := hprime_6297, heq := rfl },
  { C := 3380195, D := 1824768, P := 2140855960517, Q := 1982859540480, lo := 1086163, hi := 2172322, k := 6662465456465, N0 := 52367134071717751321591943753239426735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (89, 1), (113, 1), (48995299, 1), (629579586347403728089, 1)], hprime := hprime_6298, heq := rfl },
  { C := 3380195, D := 1824768, P := 2140476037543, Q := 1982507654400, lo := 1087141, hi := 2174280, k := 6655285697515, N0 := 52348549207742513784046988908455486485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (3467, 1), (60345977450569, 1), (334698312114403, 1)], hprime := hprime_6299, heq := rfl },
  { C := 3380195, D := 1824768, P := 2140436045651, Q := 1982470613760, lo := 1087245, hi := 2174486, k := 6654529933415, N0 := 52346593098146765793535644275384741785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (131, 1), (191, 1), (29179, 1), (263591, 1), (1611378150830941373, 1)], hprime := hprime_6300, heq := rfl },
  { C := 3380195, D := 1824768, P := 2140256082137, Q := 1982303930880, lo := 1087709, hi := 2175415, k := 6651128994965, N0 := 52337791057243462570923893933409936235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5766107, 1), (28628109397, 1), (13147789960394591, 1)], hprime := hprime_6301, heq := rfl },
  { C := 3380195, D := 1824768, P := 2140196094299, Q := 1982248369920, lo := 1087864, hi := 2175725, k := 6649995348815, N0 := 52334857208073596430546389458270532785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (241, 1), (2161, 1), (28081, 1), (39841, 1), (16408289524640777, 1)], hprime := hprime_6302, heq := rfl },
  { C := 3380195, D := 1824768, P := 2140076118623, Q := 1982137248000, lo := 1088174, hi := 2176345, k := 6647728056515, N0 := 52328989756430716550530998966270023485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2979582239, 1), (65605913357, 1), (11100862449493, 1)], hprime := hprime_6303, heq := rfl },
  { C := 3380195, D := 1824768, P := 2139996134839, Q := 1982063166720, lo := 1088381, hi := 2176759, k := 6646216528315, N0 := 52325078304740539149587122681438793285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (19073, 1), (12139573, 1), (131492519, 1), (71268752292509, 1)], hprime := hprime_6304, heq := rfl },
  { C := 3380195, D := 1824768, P := 2139896155109, Q := 1981970565120, lo := 1088639, hi := 2177276, k := 6644327118065, N0 := 52320189195708527732356959373965003535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1709, 1), (225371, 1), (5633028455255709342269131, 1)], hprime := hprime_6305, heq := rfl },
  { C := 3380195, D := 1824768, P := 2139876159163, Q := 1981952044800, lo := 1088691, hi := 2177379, k := 6643949236015, N0 := 52319211401312886826770884318945611985, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (953, 1), (19130840947571082306680147477, 1)], hprime := hprime_6306, heq := rfl },
  { C := 3380195, D := 1824768, P := 2139776179433, Q := 1981859443200, lo := 1088950, hi := 2177897, k := 6642059825765, N0 := 52314322566388489188140297076225486235, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (151, 1), (350406808157129291392036597079, 1)], hprime := hprime_6307, heq := rfl },
  { C := 3380195, D := 1824768, P := 2139656203757, Q := 1981748321280, lo := 1089261, hi := 2178518, k := 6639792533465, N0 := 52308456265997587178243126056190365735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (32375004265009755604050941264767, 1)], hprime := hprime_6308, heq := rfl },
  { C := 3380195, D := 1824768, P := 2139636207811, Q := 1981729800960, lo := 1089313, hi := 2178622, k := 6639414651415, N0 := 52307478581244991784096881427072439785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (6601558891901, 1), (1720270137678258449, 1)], hprime := hprime_6309, heq := rfl },
  { C := 3380195, D := 1824768, P := 2139596215919, Q := 1981692760320, lo := 1089416, hi := 2178829, k := 6638658887315, N0 := 52305523239150562373664349775311954285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (50867, 1), (589793, 1), (10328244395224971753427, 1)], hprime := hprime_6310, heq := rfl },
  { C := 3380195, D := 1824768, P := 1791246840653, Q := 1659050265600, lo := 108946254, hi := 217892505, k := 55575694265, N0 := 36660162764468102110237317682166641735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (56263, 1), (27019931090318846345337691003, 1)], hprime := hprime_6311, heq := rfl },
  { C := 3380195, D := 1824768, P := 2139456244297, Q := 1981563118080, lo := 1089779, hi := 2179555, k := 6636013712965, N0 := 52298679829633053904680043862141602235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (167, 1), (13625699, 1), (136153922586324552274019, 1)], hprime := hprime_6312, heq := rfl },
  { C := 3380195, D := 1824768, P := 2139336268621, Q := 1981451996160, lo := 1090090, hi := 2180178, k := 6633746420665, N0 := 52292814406386515986301516249318206535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (4999, 1), (13992970527351814422946661861, 1)], hprime := hprime_6313, heq := rfl },
  { C := 3380195, D := 1824768, P := 2139296276729, Q := 1981414955520, lo := 1090194, hi := 2180386, k := 6632990656565, N0 := 52290859338399700354468560662311385035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (581905075189, 1), (14499507282337816133, 1)], hprime := hprime_6314, heq := rfl },
  { C := 3380195, D := 1824768, P := 2139096317269, Q := 1981229752320, lo := 1090714, hi := 2181425, k := 6629211836065, N0 := 52281084546680849752502934856784605535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (179304011, 1), (12091141877633555944976719, 1)], hprime := hprime_6315, heq := rfl },
  { C := 3380195, D := 1824768, P := 2139056325377, Q := 1981192711680, lo := 1090818, hi := 2181632, k := 6628456071965, N0 := 52279129697980125143549640121580715235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4988681, 1), (434565604140717410592445769, 1)], hprime := hprime_6316, heq := rfl },
  { C := 3380195, D := 1824768, P := 2139036329431, Q := 1981174191360, lo := 1090870, hi := 2181736, k := 6628078189915, N0 := 52278152287335143528002971557216453285, pe := [(5, 1), (7, 3), (13, 1), (23, 1), (53, 1), (1567, 1), (357194801, 1), (3436646971687427951, 1)], hprime := hprime_6317, heq := rfl },
  { C := 3380195, D := 1824768, P := 2138996337539, Q := 1981137150720, lo := 1090974, hi := 2181944, k := 6627322425815, N0 := 52276197493455941674769592034963295785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (67, 1), (39461, 1), (66301, 1), (1313999, 1), (154286840571163, 1)], hprime := hprime_6318, heq := rfl },
  { C := 3380195, D := 1824768, P := 2138856365917, Q := 1981007508480, lo := 1091338, hi := 2182673, k := 6624677251465, N0 := 52269356002691729655982318575068591735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (53569, 1), (10976143, 1), (216844127843281650451, 1)], hprime := hprime_6319, heq := rfl },
  { C := 3380195, D := 1824768, P := 131818579093, Q := 122090189760, lo := 10915896, hi := 21831789, k := 40818688225, N0 := 198534872688140299297180120662425375, pe := [(5, 3), (7, 1), (23, 1), (71, 1), (138944885093615816147094826813, 1)], hprime := hprime_6320, heq := rfl },
  { C := 3380195, D := 1824768, P := 2138756386187, Q := 1980914906880, lo := 1091598, hi := 2183193, k := 6622787841215, N0 := 52264469497682049135448127882754609985, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (311, 1), (21061757, 1), (25287133, 1), (143788220288719, 1)], hprime := hprime_6321, heq := rfl },
  { C := 3380195, D := 1824768, P := 2138576422673, Q := 1980748224000, lo := 1092067, hi := 2184131, k := 6619386902765, N0 := 52255674364290613133545694372572137235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (54667, 1), (382335397, 1), (4507633581456407057, 1)], hprime := hprime_6322, heq := rfl },
  { C := 3380195, D := 1824768, P := 2138436451051, Q := 1980618581760, lo := 1092432, hi := 2184862, k := 6616741728415, N0 := 52248834216653708629896343629970386785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (80314489, 1), (3409097912291, 1), (7913269622641, 1)], hprime := hprime_6323, heq := rfl },
  { C := 3380195, D := 1824768, P := 2138376463213, Q := 1980563020800, lo := 1092589, hi := 2185175, k := 6615608082265, N0 := 52245902861863127874774981344089325735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6830060113, 1), (317205308222161333159853, 1)], hprime := hprime_6324, heq := rfl },
  { C := 3380195, D := 1824768, P := 2138156507807, Q := 1980359297280, lo := 1093163, hi := 2186324, k := 6611451379715, N0 := 52235155264507207137735564862059839485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2166085642318358164533923485882639, 1)], hprime := hprime_6325, heq := rfl },
  { C := 3380195, D := 1824768, P := 2138036532131, Q := 1980248175360, lo := 1093477, hi := 2186951, k := 6609184087415, N0 := 52229293404659648341151526091034075785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (1217, 1), (12211, 1), (458791, 1), (337246321, 1), (2017000861, 1)], hprime := hprime_6326, heq := rfl },
  { C := 3380195, D := 1824768, P := 2137896560509, Q := 1980118533120, lo := 1093843, hi := 2187683, k := 6606538913065, N0 := 52222454983900710642679504556380408535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7372063, 1), (777115753387, 1), (378003017839289, 1)], hprime := hprime_6327, heq := rfl },
  { C := 3380195, D := 1824768, P := 2137836572671, Q := 1980062972160, lo := 1094000, hi := 2187997, k := 6605405266915, N0 := 52219524369200687089776997645334240285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (19, 2), (53, 1), (353, 1), (4171436081503, 1), (239623398634073, 1)], hprime := hprime_6328, heq := rfl },
  { C := 3380195, D := 1824768, P := 2137776584833, Q := 1980007411200, lo := 1094157, hi := 2188311, k := 6604271620765, N0 := 52216593836732947670454363553714171235, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (61, 1), (281, 1), (883, 1), (1187, 1), (199361207, 1), (2978084407769, 1)], hprime := hprime_6329, heq := rfl },
  { C := 3380195, D := 1824768, P := 2137556629427, Q := 1979803687680, lo := 1094734, hi := 2189464, k := 6600114918215, N0 := 52205849254560778498010283783974988985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2164870381694413373336524312003939, 1)], hprime := hprime_6330, heq := rfl },
  { C := 3380195, D := 1824768, P := 2137476645643, Q := 1979729606400, lo := 1094943, hi := 2189884, k := 6598603390015, N0 := 52201942407878512577539285387005313985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (182838062665631, 1), (381918848446533499, 1)], hprime := hprime_6331, heq := rfl },
  { C := 3380195, D := 1824768, P := 1818001416401, Q := 1683830453760, lo := 10950461, hi := 21900919, k := 561181877165, N0 := 37763477857169351299678541021199998035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1447, 1), (59263, 1), (111467, 1), (199441699, 1), (28325153917, 1)], hprime := hprime_6332, heq := rfl },
  { C := 3380195, D := 1824768, P := 2137076726723, Q := 1979359200000, lo := 1095994, hi := 2191985, k := 6591045749015, N0 := 52182410367328093203980901920186250985, pe := [(5, 1), (7, 4), (13, 1), (19, 1), (53, 1), (146033, 1), (62839224709, 1), (36183229200011, 1)], hprime := hprime_6333, heq := rfl },
  { C := 3380195, D := 1824768, P := 2136936755101, Q := 1979229557760, lo := 1096362, hi := 2192721, k := 6588400574665, N0 := 52175575016574429825824132310773620535, pe := [(5, 1), (7, 2), (13, 2), (29, 1), (53, 1), (1542017579, 1), (531681149467783095689, 1)], hprime := hprime_6334, heq := rfl },
  { C := 3380195, D := 1824768, P := 2136836775371, Q := 1979136956160, lo := 1096625, hi := 2193248, k := 6586511164415, N0 := 52170692897286569762883158654518262785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (947, 1), (197651, 1), (11558203684462041740794147, 1)], hprime := hprime_6335, heq := rfl },
  { C := 3380195, D := 1824768, P := 2136776787533, Q := 1979081395200, lo := 1096783, hi := 2193564, k := 6585377518265, N0 := 52167763735356899236558404886666513735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (342108470167, 1), (6323406876255088780267, 1)], hprime := hprime_6336, heq := rfl },
  { C := 3380195, D := 1824768, P := 2136696803749, Q := 1979007313920, lo := 1096994, hi := 2193985, k := 6583865990065, N0 := 52163858314034224964805202026415891535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (167, 1), (571, 1), (232409, 1), (709519, 1), (7240345458850613, 1)], hprime := hprime_6337, heq := rfl },
  { C := 3380195, D := 1824768, P := 2136156913207, Q := 1978507265280, lo := 1098419, hi := 2196835, k := 6573663174715, N0 := 52137500543907385841935168823037804485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (149, 1), (1116177645681543486975005409847, 1)], hprime := hprime_6338, heq := rfl },
  { C := 3380195, D := 1824768, P := 2136056933477, Q := 1978414663680, lo := 1098683, hi := 2197364, k := 6571773764465, N0 := 52132620206319015339891439587681262735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (16823, 1), (34549, 1), (1215769, 1), (3059372053219483103, 1)], hprime := hprime_6339, heq := rfl },
  { C := 3380195, D := 1824768, P := 2135976949693, Q := 1978340582400, lo := 1098895, hi := 2197787, k := 6570262236265, N0 := 52128716100712887205416201838248227735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2161671826693464117993622303058189, 1)], hprime := hprime_6340, heq := rfl },
  { C := 3380195, D := 1824768, P := 2135936957801, Q := 1978303541760, lo := 1099001, hi := 2197999, k := 6569506472165, N0 := 52126764102731345893898498176482443035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (257, 1), (1479459481, 1), (299215233257299453883, 1)], hprime := hprime_6341, heq := rfl },
  { C := 3380195, D := 1824768, P := 2135796986179, Q := 1978173899520, lo := 1099371, hi := 2198740, k := 6566861297815, N0 := 52119932397608945771116090228293543785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (32503, 1), (136861, 1), (974653, 1), (29323410182794573, 1)], hprime := hprime_6342, heq := rfl },
  { C := 3380195, D := 1824768, P := 2135697006449, Q := 1978081297920, lo := 1099636, hi := 2199270, k := 6564971887565, N0 := 52115052882343416604871089187197994035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1831, 1), (1180286860086684504872170956439, 1)], hprime := hprime_6343, heq := rfl },
  { C := 3380195, D := 1824768, P := 2135677010503, Q := 1978062777600, lo := 1099689, hi := 2199376, k := 6564594005515, N0 := 52114077006701072149482046585454250485, pe := [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (89, 1), (74297, 1), (1138740069725175631027609, 1)], hprime := hprime_6344, heq := rfl },
  { C := 3380195, D := 1824768, P := 2135557034827, Q := 1977951655680, lo := 1100008, hi := 2200012, k := 6562326713215, N0 := 52108221944722335062167494220319353985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (49562530441849, 1), (2294626028835683969, 1)], hprime := hprime_6345, heq := rfl },
  { C := 3380195, D := 1824768, P := 2135457055097, Q := 1977859054080, lo := 1100273, hi := 2200543, k := 6560437302965, N0 := 52103342977672033453121645308731132235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (953, 1), (4598736252742991329706791541, 1)], hprime := hprime_6346, heq := rfl },
  { C := 3380195, D := 1824768, P := 2135137119961, Q := 1977562728960, lo := 1101123, hi := 2202243, k := 6554391190165, N0 := 52087731818113705464332554754269341035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2489886541, 1), (867498280057677461883149, 1)], hprime := hprime_6347, heq := rfl },
  { C := 3380195, D := 1824768, P := 2135097128069, Q := 1977525688320, lo := 1101229, hi := 2202455, k := 6553635426065, N0 := 52085780587633482732893664073813815535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (601, 1), (1051, 1), (2116720551431, 1), (1615441354528289, 1)], hprime := hprime_6348, heq := rfl },
  { C := 3380195, D := 1824768, P := 2134957156447, Q := 1977396046080, lo := 1101602, hi := 2203200, k := 6550990251715, N0 := 52078951568765697640387101560210823485, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (9059, 1), (260329, 1), (5559133, 1), (3830863137347971, 1)], hprime := hprime_6349, heq := rfl },
  { C := 3380195, D := 1824768, P := 2134897168609, Q := 1977340485120, lo := 1101761, hi := 2203520, k := 6549856605565, N0 := 52076024983447596632898362801043516035, pe := [(5, 1), (7, 1), (13, 1), (23, 2), (31, 1), (53, 1), (21503, 1), (6123985301229476835348097, 1)], hprime := hprime_6350, heq := rfl },
  { C := 3380195, D := 1824768, P := 2134797188879, Q := 1977247883520, lo := 1102028, hi := 2204052, k := 6547967195315, N0 := 52071147523989170806150182245600446285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (4751, 1), (23920554951438827367264504011, 1)], hprime := hprime_6351, heq := rfl },
  { C := 3380195, D := 1824768, P := 2134477253743, Q := 1976951558400, lo := 1102881, hi := 2205759, k := 6541921082515, N0 := 52055541188724845320713630430803141485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (121940971, 1), (4103959904477, 1), (4313471586817, 1)], hprime := hprime_6352, heq := rfl },
  { C := 3380195, D := 1824768, P := 2134377274013, Q := 1976858956800, lo := 1103148, hi := 2206292, k := 6540031672265, N0 := 52050664688643067719063966101997895735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (69626941722315875835631638856819, 1)], hprime := hprime_6353, heq := rfl },
  { C := 3380195, D := 1824768, P := 2134237302391, Q := 1976729314560, lo := 1103522, hi := 2207040, k := 6537386497915, N0 := 52043837972279238366793842532325681285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9133, 1), (29573, 1), (26211767, 1), (304843479559578353, 1)], hprime := hprime_6354, heq := rfl },
  { C := 3380195, D := 1824768, P := 2134177314553, Q := 1976673753600, lo := 1103682, hi := 2207361, k := 6536252851765, N0 := 52040912373748546962263577606271564235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2841869, 1), (3828667976869, 1), (198337975169449, 1)], hprime := hprime_6355, heq := rfl },
  { C := 3380195, D := 1824768, P := 1817761465049, Q := 1683608209920, lo := 11038209, hi := 22076415, k := 556647292565, N0 := 37753509961205053903954903865218589035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9439, 1), (20879, 1), (18698909, 1), (424832878069504621, 1)], hprime := hprime_6356, heq := rfl },
  { C := 3380195, D := 1824768, P := 2134057338877, Q := 1976562631680, lo := 1104003, hi := 2208003, k := 6533985559465, N0 := 52035061423384016553942666212441627735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3323729, 1), (147683007599, 1), (4395949256592659, 1)], hprime := hprime_6357, heq := rfl },
  { C := 3380195, D := 1824768, P := 190362239819, Q := 176313392640, lo := 1104662, hi := 2209322, k := 582496830335, N0 := 414043065503760149699614866342132865, pe := [(5, 1), (7, 2), (23, 1), (11701, 1), (6279551342448303923236296799, 1)], hprime := hprime_6358, heq := rfl },
  { C := 3380195, D := 1824768, P := 2133637424011, Q := 1976173704960, lo := 1105128, hi := 2210253, k := 6526050036415, N0 := 52014585687425110332585470145958974785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (4129, 1), (144461, 1), (46198390349, 1), (1168263291617, 1)], hprime := hprime_6359, heq := rfl },
  { C := 3380195, D := 1824768, P := 2133537444281, Q := 1976081103360, lo := 1105396, hi := 2210789, k := 6524160626165, N0 := 52009711106096629181132838270429377035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (3069637, 1), (4475179934444646201339001, 1)], hprime := hprime_6360, heq := rfl },
  { C := 3380195, D := 1824768, P := 2133477456443, Q := 1976025542400, lo := 1105557, hi := 2211111, k := 6523026980015, N0 := 52006786466942586001701089571013083985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (14282222866134701135893020768589, 1)], hprime := hprime_6361, heq := rfl },
  { C := 3380195, D := 1824768, P := 2133397472659, Q := 1975951461120, lo := 1105772, hi := 2211541, k := 6521515451815, N0 := 52002887075987414859138560135343069785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (32933, 1), (171287201, 1), (382282116893973733223, 1)], hprime := hprime_6362, heq := rfl },
  { C := 3380195, D := 1824768, P := 2133177517253, Q := 1975747737600, lo := 1106363, hi := 2212723, k := 6517358749265, N0 := 51992164504656632108240438365323106735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (14469861139271592107794568911361, 1)], hprime := hprime_6363, heq := rfl },
  { C := 3380195, D := 1824768, P := 2133157521307, Q := 1975729217280, lo := 1106417, hi := 2212831, k := 6516980867215, N0 := 51991189780266265522969615235544751985, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (107, 1), (197, 1), (411529, 1), (86768299, 1), (58456778402879, 1)], hprime := hprime_6364, heq := rfl },
  { C := 3380195, D := 1824768, P := 2133057541577, Q := 1975636615680, lo := 1106686, hi := 2213369, k := 6515091456965, N0 := 51986316295368239485915287619029810235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (113, 1), (3001, 1), (41993653613, 1), (6581817590261747, 1)], hprime := hprime_6365, heq := rfl },
  { C := 3380195, D := 1824768, P := 2132937565901, Q := 1975525493760, lo := 1107009, hi := 2214015, k := 6512824164665, N0 := 51980468415008983397909628150440910535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (379, 1), (431, 1), (87767, 1), (1009064482978234538627, 1)], hprime := hprime_6366, heq := rfl },
  { C := 3380195, D := 1824768, P := 2132857582117, Q := 1975451412480, lo := 1107224, hi := 2214446, k := 6511312636465, N0 := 51976570010841221858305572547884086735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7753, 1), (3959257999, 1), (70216109645277797987, 1)], hprime := hprime_6367, heq := rfl },
  { C := 3380195, D := 1824768, P := 2132757602387, Q := 1975358810880, lo := 1107494, hi := 2214985, k := 6509423226215, N0 := 51971697211212230267750185093253304985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (465930090252373, 1), (4625502018029201143, 1)], hprime := hprime_6368, heq := rfl },
  { C := 3380195, D := 1824768, P := 2132637626711, Q := 1975247688960, lo := 1107817, hi := 2215632, k := 6507155933915, N0 := 51965850153175815515543253818925397285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (24451345673, 1), (561343053365405705819, 1)], hprime := hprime_6369, heq := rfl },
  { C := 3380195, D := 1824768, P := 2132457663197, Q := 1975081006080, lo := 1108303, hi := 2216603, k := 6503754995465, N0 := 51957080182863324389081903053129279735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (653357, 1), (4580897, 1), (102839120905864207063, 1)], hprime := hprime_6370, heq := rfl },
  { C := 3380195, D := 1824768, P := 2132437667251, Q := 1975062485760, lo := 1108357, hi := 2216711, k := 6503377113415, N0 := 51956105787402094338130571201055321785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (155387, 1), (2464056209, 1), (5627092231748898473, 1)], hprime := hprime_6371, heq := rfl },
  { C := 3380195, D := 1824768, P := 2132377679413, Q := 1975006924800, lo := 1108519, hi := 2217036, k := 6502243467265, N0 := 51953182655839926940996490857784180735, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (140759, 1), (6565961961799, 1), (54210311219503, 1)], hprime := hprime_6372, heq := rfl },
  { C := 3380195, D := 1824768, P := 2132197715899, Q := 1974840241920, lo := 1109006, hi := 2218009, k := 6498842528815, N0 := 51944413754547129551073486744527352785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2617, 1), (16304064037, 1), (50483794224025324871, 1)], hprime := hprime_6373, heq := rfl },
  { C := 3380195, D := 1824768, P := 2132097736169, Q := 1974747640320, lo := 1109276, hi := 2218550, k := 6496953118565, N0 := 51939542462510013742815767646041723035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1847, 1), (1166121916998958894577087200847, 1)], hprime := hprime_6374, heq := rfl },
  { C := 3380195, D := 1824768, P := 2132037748331, Q := 1974692079360, lo := 1109439, hi := 2218874, k := 6495819472415, N0 := 51936619796930789769300966612851810785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (263, 1), (5927, 1), (1993711, 1), (99000068226798790867, 1)], hprime := hprime_6375, heq := rfl },
  { C := 3380195, D := 1824768, P := 2131857784817, Q := 1974525396480, lo := 1109926, hi := 2219849, k := 6492418533965, N0 := 51927852293586822650235800429838669235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2879, 1), (4999, 1), (1660783, 1), (90089754244804172423, 1)], hprime := hprime_6376, heq := rfl },
  { C := 3380195, D := 1824768, P := 2131797796979, Q := 1974469835520, lo := 1110089, hi := 2220174, k := 6491284887815, N0 := 51924929956936735211040490674353153785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (8377, 1), (8291601927754735852003657957, 1)], hprime := hprime_6377, heq := rfl },
  { C := 3380195, D := 1824768, P := 2131737809141, Q := 1974414274560, lo := 1110251, hi := 2220500, k := 6490151241665, N0 := 51922007702518931905425053738293737535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (12919, 1), (22193, 1), (577664856792804338126879, 1)], hprime := hprime_6378, heq := rfl },
  { C := 3380195, D := 1824768, P := 2131657825357, Q := 1974340193280, lo := 1110468, hi := 2220934, k := 6488639713465, N0 := 51918111491212080594617606653766225735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4051, 1), (7077199, 1), (13934324281, 1), (5389172147081, 1)], hprime := hprime_6379, heq := rfl },
  { C := 3380195, D := 1824768, P := 2131597837519, Q := 1974284632320, lo := 1110631, hi := 2221259, k := 6487506067315, N0 := 51915189428669606934021872963034374285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2152817309917877127680774329796159, 1)], hprime := hprime_6380, heq := rfl },
  { C := 3380195, D := 1824768, P := 2131497857789, Q := 1974192030720, lo := 1110903, hi := 2221802, k := 6485616657065, N0 := 51910319507170560018762034188317064535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1493, 1), (29563511, 1), (41698812091, 1), (1169571925213, 1)], hprime := hprime_6381, heq := rfl },
  { C := 3380195, D := 1824768, P := 2131377882113, Q := 1974080908800, lo := 1111228, hi := 2222454, k := 6483349364765, N0 := 51904475902890078876909761329885323235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (6663693627848766312208818982043, 1)], hprime := hprime_6382, heq := rfl },
  { C := 3380195, D := 1824768, P := 2131297898329, Q := 1974006827520, lo := 1111446, hi := 2222889, k := 6481837836565, N0 := 51900580349441500634741296800766605035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2152211501117209232209881683631209, 1)], hprime := hprime_6383, heq := rfl },
  { C := 3380195, D := 1824768, P := 2131057946977, Q := 1973784583680, lo := 1112099, hi := 2224195, k := 6477303251965, N0 := 51888894566240129999754546620622175235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (307389559350967862324898827763527, 1)], hprime := hprime_6384, heq := rfl },
  { C := 3380195, D := 1824768, P := 2130957967247, Q := 1973691982080, lo := 1112371, hi := 2224739, k := 6475413841715, N0 := 51884025878225345088192800137296353485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (67, 1), (941, 1), (2625056302157647345603402349, 1)], hprime := hprime_6385, heq := rfl },
  { C := 3380195, D := 1824768, P := 2130897979409, Q := 1973636421120, lo := 1112535, hi := 2225066, k := 6474280195565, N0 := 51881104775059519652695582673202326035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (33119, 1), (15073133, 1), (4309642078174938144667, 1)], hprime := hprime_6386, heq := rfl },
  { C := 3380195, D := 1824768, P := 2130877983463, Q := 1973617900800, lo := 1112589, hi := 2225175, k := 6473902313515, N0 := 51880131092278085426103148589487894485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (164071, 1), (13112393488285606797747653009, 1)], hprime := hprime_6387, heq := rfl },
  { C := 3380195, D := 1824768, P := 1817521513697, Q := 1683385966080, lo := 11127398, hi := 22254793, k := 552112707965, N0 := 37743543380957302645509231820054767235, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (4019, 1), (1794641321809193377471605443, 1)], hprime := hprime_6388, heq := rfl },
  { C := 3380195, D := 1824768, P := 2130758007787, Q := 1973506778880, lo := 1112916, hi := 2225829, k := 6471635021215, N0 := 51874289187464809711568247332528869985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (41, 1), (53, 1), (9011, 1), (13477, 1), (688637, 1), (27277001551352807, 1)], hprime := hprime_6389, heq := rfl },
  { C := 3380195, D := 1824768, P := 1817501517751, Q := 1683367445760, lo := 11134897, hi := 22269791, k := 551734825915, N0 := 37742712891993306359335333963654409285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (4651, 1), (393187, 1), (10836470137, 1), (281064631831, 1)], hprime := hprime_6390, heq := rfl },
  { C := 3380195, D := 1824768, P := 2130538052381, Q := 1973303055360, lo := 1113516, hi := 2227030, k := 6467478318665, N0 := 51863579882942533844889607096586244535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (25031077, 1), (375197733180978703997173, 1)], hprime := hprime_6391, heq := rfl },
  { C := 3380195, D := 1824768, P := 2130478064543, Q := 1973247494400, lo := 1113680, hi := 2227358, k := 6466344672515, N0 := 51860659355402697344451499368474911485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (22757195313737, 1), (94500048404283095447, 1)], hprime := hprime_6392, heq := rfl },
  { C := 3380195, D := 1824768, P := 2130358088867, Q := 1973136372480, lo := 1114008, hi := 2228013, k := 6464077380215, N0 := 51854818547019876744314902370530542985, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (349, 1), (51776115486033599081527040969, 1)], hprime := hprime_6393, heq := rfl },
  { C := 3380195, D := 1824768, P := 2130238113191, Q := 1973025250560, lo := 1114336, hi := 2228670, k := 6461810087915, N0 := 51848978067566192678497796650290571285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (14149, 1), (254655341, 1), (1082985894170458801, 1)], hprime := hprime_6394, heq := rfl },
  { C := 3380195, D := 1824768, P := 2129998161839, Q := 1972803006720, lo := 1114993, hi := 2229984, k := 6457275503315, N0 := 51837298095446234149822059042923818285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6299, 1), (7927, 1), (22679, 1), (806208877, 1), (2354524138801, 1)], hprime := hprime_6395, heq := rfl },
  { C := 3380195, D := 1824768, P := 2129858190217, Q := 1972673364480, lo := 1115377, hi := 2230751, k := 6454630328965, N0 := 51830485385981468883990272382163834235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (61, 1), (587, 1), (5953, 1), (359085157429, 1), (1477893488809, 1)], hprime := hprime_6396, heq := rfl },
  { C := 3380195, D := 1824768, P := 2129798202379, Q := 1972617803520, lo := 1115541, hi := 2231080, k := 6453496682815, N0 := 51827565790407519230790723274214958785, pe := [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (8669, 1), (21319, 1), (6549093469, 1), (5899158003001, 1)], hprime := hprime_6397, heq := rfl },
  { C := 3380195, D := 1824768, P := 2129758210487, Q := 1972580762880, lo := 1115651, hi := 2231299, k := 6452740918715, N0 := 51825619439042821758424286546374652485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8837, 1), (605123, 1), (2983073, 1), (134723959719411593, 1)], hprime := hprime_6398, heq := rfl },
  { C := 3380195, D := 1824768, P := 2129558251027, Q := 1972395559680, lo := 1116200, hi := 2232397, k := 6448962098215, N0 := 51815888230434561953791255036680448985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (8008159373, 1), (2374458206875464947711, 1)], hprime := hprime_6399, heq := rfl }]
