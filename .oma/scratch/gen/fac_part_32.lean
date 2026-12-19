-- fac_part_32.lean (t387): gap-table entries 12800..13199 (400 entries).
-- hprime_12800.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_12800 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (83649774031280790935076092048339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP83649774031280790935076092048339

private theorem hprime_12801 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (584744299, 1), (7512186943, 1), (20300336429981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP11.primeP584744299
  · exact FacP12.primeP7512186943
  · exact FacP17.primeP20300336429981

private theorem hprime_12802 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2205563887, 1), (305495132443, 1), (3848268870799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP2205563887
  · exact FacP15.primeP305495132443
  · exact FacP16.primeP3848268870799

private theorem hprime_12803 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (406577, 1), (5336858017, 1), (1194837698296956421, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP406577
  · exact FacP12.primeP5336858017
  · exact FacP21.primeP1194837698296956421

private theorem hprime_12804 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (83612599293420818922373802876119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP83612599293420818922373802876119

private theorem hprime_12805 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 2), (53, 1), (227, 1), (554070039433, 1), (32351620266776017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP15.primeP554070039433
  · exact FacP20.primeP32351620266776017

private theorem hprime_12806 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (640499, 1), (30904355147, 1), (878703131243747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP5.primeP640499
  · exact FacP13.primeP30904355147
  · exact FacP18.primeP878703131243747

private theorem hprime_12807 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (43, 1), (53, 1), (1227212002957, 1), (99614873762992823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP15.primeP1227212002957
  · exact FacP20.primeP99614873762992823

private theorem hprime_12808 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (235307, 1), (80002229, 1), (5506520213, 1), (24999431531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP235307
  · exact FacP9.primeP80002229
  · exact FacP12.primeP5506520213
  · exact FacP13.primeP24999431531

private theorem hprime_12809 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (1847, 1), (3527, 1), (137144300407, 1), (18015488010053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP1847
  · exact FacP0.primeP3527
  · exact FacP14.primeP137144300407
  · exact FacP17.primeP18015488010053

private theorem hprime_12810 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (941, 1), (1559, 1), (1393803378337, 1), (1266990523999063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP941
  · exact FacP0.primeP1559
  · exact FacP15.primeP1393803378337
  · exact FacP19.primeP1266990523999063

private theorem hprime_12811 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (31391, 1), (2662173437159115651189397459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP2.primeP31391
  · exact FacP27.primeP2662173437159115651189397459

private theorem hprime_12812 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (359, 1), (555007098605912974264553947867, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP28.primeP555007098605912974264553947867

private theorem hprime_12813 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1777, 1), (50441, 1), (41129861, 1), (702539648443939507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1777
  · exact FacP2.primeP50441
  · exact FacP9.primeP41129861
  · exact FacP21.primeP702539648443939507

private theorem hprime_12814 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (458194667761771, 1), (5651935072459424579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP458194667761771
  · exact FacP22.primeP5651935072459424579

private theorem hprime_12815 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (2024905879, 1), (67276881649755480815009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP12.primeP2024905879
  · exact FacP24.primeP67276881649755480815009

private theorem hprime_12816 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2587959136056528492155666216878139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2587959136056528492155666216878139

private theorem hprime_12817 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (89230808170625245953074682647371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP89230808170625245953074682647371

private theorem hprime_12818 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (29389, 1), (2592221839, 1), (693178216609208521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP29389
  · exact FacP12.primeP2592221839
  · exact FacP21.primeP693178216609208521

private theorem hprime_12819 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (431, 1), (32625634838605841545077020453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP431
  · exact FacP28.primeP32625634838605841545077020453

private theorem hprime_12820 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (24251, 1), (106673567971653720787309000559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP24251
  · exact FacP28.primeP106673567971653720787309000559

private theorem hprime_12821 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1153027, 1), (29416881713, 1), (2459882342361589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP6.primeP1153027
  · exact FacP13.primeP29416881713
  · exact FacP19.primeP2459882342361589

private theorem hprime_12822 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (107, 1), (113, 1), (307, 1), (336832163, 1), (71332118787963211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP113
  · exact FacP0.primeP307
  · exact FacP10.primeP336832163
  · exact FacP20.primeP71332118787963211

private theorem hprime_12823 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (7907, 1), (254657503, 1), (183494724987709435897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7907
  · exact FacP10.primeP254657503
  · exact FacP23.primeP183494724987709435897

private theorem hprime_12824 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (257, 1), (73571, 1), (7126069, 1), (36422902430854319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP3.primeP73571
  · exact FacP7.primeP7126069
  · exact FacP20.primeP36422902430854319

private theorem hprime_12825 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (35141, 1), (73588307823314593063316429029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP35141
  · exact FacP28.primeP73588307823314593063316429029

private theorem hprime_12826 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (43, 1), (53, 1), (2393, 1), (10253, 1), (128998576061229001874063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP2393
  · exact FacP1.primeP10253
  · exact FacP25.primeP128998576061229001874063

private theorem hprime_12827 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (5939, 1), (103424975273, 1), (62821064496462061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP5939
  · exact FacP14.primeP103424975273
  · exact FacP20.primeP62821064496462061

private theorem hprime_12828 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (83384013542784310977451444298519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP83384013542784310977451444298519

private theorem hprime_12829 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (479, 1), (1657, 1), (116682026093, 1), (3987214441657753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP479
  · exact FacP0.primeP1657
  · exact FacP14.primeP116682026093
  · exact FacP19.primeP3987214441657753

private theorem hprime_12830 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (942699302512771, 1), (124222776253609333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP942699302512771
  · exact FacP20.primeP124222776253609333

private theorem hprime_12831 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (971, 1), (9609501825793398982529581867, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP971
  · exact FacP27.primeP9609501825793398982529581867

private theorem hprime_12832 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (18557821, 1), (1910133551, 1), (2514050390179021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP8.primeP18557821
  · exact FacP12.primeP1910133551
  · exact FacP19.primeP2514050390179021

private theorem hprime_12833 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2584240589781004116734061383357939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2584240589781004116734061383357939

private theorem hprime_12834 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2583488352120932537926017059497609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2583488352120932537926017059497609

private theorem hprime_12835 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1611947681, 1), (1602629940236411539391819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1611947681
  · exact FacP25.primeP1602629940236411539391819

private theorem hprime_12836 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (1549, 1), (5171, 1), (456611, 1), (133927093, 1), (21352023311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP1549
  · exact FacP0.primeP5171
  · exact FacP5.primeP456611
  · exact FacP10.primeP133927093
  · exact FacP13.primeP21352023311

private theorem hprime_12837 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (133588099, 1), (3574289749, 1), (23617556956891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP10.primeP133588099
  · exact FacP12.primeP3574289749
  · exact FacP17.primeP23617556956891

private theorem hprime_12838 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (191, 1), (427466710849, 1), (241405198899414041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP191
  · exact FacP15.primeP427466710849
  · exact FacP20.primeP241405198899414041

private theorem hprime_12839 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1048681, 1), (1514939916151441841575180819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1048681
  · exact FacP27.primeP1514939916151441841575180819

private theorem hprime_12840 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (207293, 1), (1779206115491527258128042859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP207293
  · exact FacP27.primeP1779206115491527258128042859

private theorem hprime_12841 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1831, 1), (5171839, 1), (54288071, 1), (5020215563017631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1831
  · exact FacP7.primeP5171839
  · exact FacP9.primeP54288071
  · exact FacP19.primeP5020215563017631

private theorem hprime_12842 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1552924165229071, 1), (1661719725102731429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP1552924165229071
  · exact FacP21.primeP1661719725102731429

private theorem hprime_12843 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (167, 1), (1301, 1), (3499769411, 1), (261045726372947819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP1301
  · exact FacP12.primeP3499769411
  · exact FacP21.primeP261045726372947819

private theorem hprime_12844 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2580392056650951067683305734693709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2580392056650951067683305734693709

private theorem hprime_12845 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (701, 1), (230471, 1), (2281477233404965598943847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP701
  · exact FacP4.primeP230471
  · exact FacP25.primeP2281477233404965598943847

private theorem hprime_12846 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2072570881, 1), (1244529261360122168078119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP2072570881
  · exact FacP25.primeP1244529261360122168078119

private theorem hprime_12847 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (79333510427, 1), (32509158202264738926067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP79333510427
  · exact FacP24.primeP32509158202264738926067

private theorem hprime_12848 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (945930253747, 1), (30633624501836577623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP15.primeP945930253747
  · exact FacP22.primeP30633624501836577623

private theorem hprime_12849 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (36647833, 1), (70368269936326911642201223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP36647833
  · exact FacP26.primeP70368269936326911642201223

private theorem hprime_12850 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (61, 1), (263, 1), (8273, 1), (51536257947489460463963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP263
  · exact FacP0.primeP8273
  · exact FacP24.primeP51536257947489460463963

private theorem hprime_12851 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3391, 1), (760379464476257422055643975979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3391
  · exact FacP28.primeP760379464476257422055643975979

private theorem hprime_12852 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (72707, 1), (2116764023597, 1), (112438691914729, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP3.primeP72707
  · exact FacP16.primeP2116764023597
  · exact FacP18.primeP112438691914729

private theorem hprime_12853 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (151, 1), (26177, 1), (93183919324684665921767831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP1.primeP26177
  · exact FacP26.primeP93183919324684665921767831

private theorem hprime_12854 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (344459563541, 1), (7483431553693845822049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP344459563541
  · exact FacP24.primeP7483431553693845822049

private theorem hprime_12855 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (48634927810118082126329437043453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP48634927810118082126329437043453

private theorem hprime_12856 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12512947, 1), (7261924783, 1), (28363555309958039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP12512947
  · exact FacP12.primeP7261924783
  · exact FacP20.primeP28363555309958039

private theorem hprime_12857 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (933847, 1), (17140588675910567160889177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP5.primeP933847
  · exact FacP26.primeP17140588675910567160889177

private theorem hprime_12858 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (510635633, 1), (2014773611, 1), (86363928377057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP11.primeP510635633
  · exact FacP12.primeP2014773611
  · exact FacP17.primeP86363928377057

private theorem hprime_12859 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (5493513899696242976773631509831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP29.primeP5493513899696242976773631509831

private theorem hprime_12860 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (770776133, 1), (3342450769357354004956783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP770776133
  · exact FacP25.primeP3342450769357354004956783

private theorem hprime_12861 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (736077997033, 1), (152161353670047070871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP15.primeP736077997033
  · exact FacP23.primeP152161353670047070871

private theorem hprime_12862 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (8281731694387892031101877377299, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP29.primeP8281731694387892031101877377299

private theorem hprime_12863 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (42859, 1), (8583697922418695498546571143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP42859
  · exact FacP27.primeP8583697922418695498546571143

private theorem hprime_12864 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (11311, 1), (8693278301, 1), (90613899625005971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP1.primeP11311
  · exact FacP13.primeP8693278301
  · exact FacP20.primeP90613899625005971

private theorem hprime_12865 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7177, 1), (358748092588541096726421285157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7177
  · exact FacP28.primeP358748092588541096726421285157

private theorem hprime_12866 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (61, 1), (3246772874733878342122763715323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP29.primeP3246772874733878342122763715323

private theorem hprime_12867 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (7170856647777260075411912598101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP29.primeP7170856647777260075411912598101

private theorem hprime_12868 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (353, 1), (2557, 1), (74551, 1), (5190321467, 1), (1052947782311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP0.primeP2557
  · exact FacP3.primeP74551
  · exact FacP12.primeP5190321467
  · exact FacP15.primeP1052947782311

private theorem hprime_12869 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2573763389463569179023746452308209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2573763389463569179023746452308209

private theorem hprime_12870 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (3253697932775738480977299869099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP29.primeP3253697932775738480977299869099

private theorem hprime_12871 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (599, 1), (13029125212507, 1), (619936769908549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP599
  · exact FacP16.primeP13029125212507
  · exact FacP18.primeP619936769908549

private theorem hprime_12872 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (111870116449970476782671298441233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP111870116449970476782671298441233

private theorem hprime_12873 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (21664371217, 1), (997939370366124173693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP13.primeP21664371217
  · exact FacP23.primeP997939370366124173693

private theorem hprime_12874 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1840235587, 1), (1398029476230794420605547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP1840235587
  · exact FacP25.primeP1398029476230794420605547

private theorem hprime_12875 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (419, 1), (4099521150896701505407532594887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP419
  · exact FacP29.primeP4099521150896701505407532594887

private theorem hprime_12876 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (17030755075804926098845462425239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP29.primeP17030755075804926098845462425239

private theorem hprime_12877 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (587, 1), (1367, 1), (10753, 1), (42564722263823526962101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP587
  · exact FacP0.primeP1367
  · exact FacP1.primeP10753
  · exact FacP24.primeP42564722263823526962101

private theorem hprime_12878 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (3037, 1), (27653, 1), (160711, 1), (18141407, 1), (256039608767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP3037
  · exact FacP1.primeP27653
  · exact FacP3.primeP160711
  · exact FacP8.primeP18141407
  · exact FacP15.primeP256039608767

private theorem hprime_12879 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (290711, 1), (780418454010229733301730507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP290711
  · exact FacP27.primeP780418454010229733301730507

private theorem hprime_12880 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (3257, 1), (49279, 1), (552216689072081403760847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP3257
  · exact FacP2.primeP49279
  · exact FacP25.primeP552216689072081403760847

private theorem hprime_12881 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5801, 1), (55691, 1), (553171, 1), (14379718902089939669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5801
  · exact FacP2.primeP55691
  · exact FacP5.primeP553171
  · exact FacP22.primeP14379718902089939669

private theorem hprime_12882 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (719, 1), (57050387, 1), (1435915531, 1), (43622864688173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP719
  · exact FacP9.primeP57050387
  · exact FacP11.primeP1435915531
  · exact FacP17.primeP43622864688173

private theorem hprime_12883 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2569128394815675698971626544782359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2569128394815675698971626544782359

private theorem hprime_12884 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (571, 1), (264653963920600038850885685227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP571
  · exact FacP28.primeP264653963920600038850885685227

private theorem hprime_12885 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (30949101489450235088853173519933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP29.primeP30949101489450235088853173519933

private theorem hprime_12886 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (2857026244408982994670213338091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP2857026244408982994670213338091

private theorem hprime_12887 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (29063, 1), (4833397, 1), (18283470365943476728849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP29063
  · exact FacP7.primeP4833397
  · exact FacP24.primeP18283470365943476728849

private theorem hprime_12888 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (241, 1), (10942471681, 1), (19874018434028901841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP13.primeP10942471681
  · exact FacP22.primeP19874018434028901841

private theorem hprime_12889 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (61, 1), (1693, 1), (315278407, 1), (3429063633397834753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP1693
  · exact FacP10.primeP315278407
  · exact FacP21.primeP3429063633397834753

private theorem hprime_12890 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (83, 1), (4003, 1), (11491, 1), (7390930527659845325011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP4003
  · exact FacP1.primeP11491
  · exact FacP24.primeP7390930527659845325011

private theorem hprime_12891 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1297, 1), (50549, 1), (39157949593012686127734103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1297
  · exact FacP2.primeP50549
  · exact FacP26.primeP39157949593012686127734103

private theorem hprime_12892 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (89, 1), (1871, 1), (75944745764273682948155627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP1871
  · exact FacP26.primeP75944745764273682948155627

private theorem hprime_12893 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3594691088629, 1), (714111690854863511291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP3594691088629
  · exact FacP23.primeP714111690854863511291

private theorem hprime_12894 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1562045503, 1), (1643223841795477586967163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1562045503
  · exact FacP25.primeP1643223841795477586967163

private theorem hprime_12895 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (174238116746051, 1), (2104067413774093337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP174238116746051
  · exact FacP21.primeP2104067413774093337

private theorem hprime_12896 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (6781, 1), (703728767141, 1), (17344051606653659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP6781
  · exact FacP15.primeP703728767141
  · exact FacP20.primeP17344051606653659

private theorem hprime_12897 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (167, 1), (1567, 1), (356441, 1), (1447695132524218855769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP1567
  · exact FacP4.primeP356441
  · exact FacP23.primeP1447695132524218855769

private theorem hprime_12898 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (98947, 1), (248707, 1), (104249955142133361089041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP98947
  · exact FacP4.primeP248707
  · exact FacP24.primeP104249955142133361089041

private theorem hprime_12899 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1069, 1), (20161, 1), (204761872361, 1), (581186720508311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1069
  · exact FacP1.primeP20161
  · exact FacP14.primeP204761872361
  · exact FacP18.primeP581186720508311

private theorem hprime_12900 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (383, 1), (9353706491, 1), (2722129762589968051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP0.primeP383
  · exact FacP13.primeP9353706491
  · exact FacP21.primeP2722129762589968051

private theorem hprime_12901 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (382313810458873, 1), (6707949309147417343, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP382313810458873
  · exact FacP22.primeP6707949309147417343

private theorem hprime_12902 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (7986611, 1), (3868137855140212040781253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP7.primeP7986611
  · exact FacP25.primeP3868137855140212040781253

private theorem hprime_12903 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (9721, 1), (11467242369593147073206607983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP1.primeP9721
  · exact FacP27.primeP11467242369593147073206607983

private theorem hprime_12904 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (761060847430619, 1), (198155928360604633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP18.primeP761060847430619
  · exact FacP20.primeP198155928360604633

private theorem hprime_12905 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7276021, 1), (352295227156552767391668179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP7276021
  · exact FacP27.primeP352295227156552767391668179

private theorem hprime_12906 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3083, 1), (8527, 1), (9931, 1), (9817492928679279130379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3083
  · exact FacP0.primeP8527
  · exact FacP1.primeP9931
  · exact FacP24.primeP9817492928679279130379

private theorem hprime_12907 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (457799, 1), (6774763, 1), (3843144917, 1), (215012076241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP457799
  · exact FacP7.primeP6774763
  · exact FacP12.primeP3843144917
  · exact FacP14.primeP215012076241

private theorem hprime_12908 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (742001503207, 1), (3453516211323706042637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP742001503207
  · exact FacP24.primeP3453516211323706042637

private theorem hprime_12909 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (953, 1), (815466919, 1), (1958797098653537916827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP953
  · exact FacP11.primeP815466919
  · exact FacP23.primeP1958797098653537916827

private theorem hprime_12910 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2562293894482825877642987730136009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2562293894482825877642987730136009

private theorem hprime_12911 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (635463419822603, 1), (4031957818033479713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP635463419822603
  · exact FacP21.primeP4031957818033479713

private theorem hprime_12912 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2561721092073218735554042028328839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2561721092073218735554042028328839

private theorem hprime_12913 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (31, 2), (53, 1), (1321, 1), (47051, 1), (538844927, 1), (1624283987743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1321
  · exact FacP2.primeP47051
  · exact FacP11.primeP538844927
  · exact FacP15.primeP1624283987743

private theorem hprime_12914 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (92993, 1), (25930586443, 1), (17412344207446151, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP3.primeP92993
  · exact FacP13.primeP25930586443
  · exact FacP20.primeP17412344207446151

private theorem hprime_12915 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (134771777838346178433077439521261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP134771777838346178433077439521261

private theorem hprime_12916 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (361817683, 1), (7076612485040611907805223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP361817683
  · exact FacP26.primeP7076612485040611907805223

private theorem hprime_12917 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (31, 1), (53, 1), (83, 1), (227, 1), (22842393436862454348268511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP227
  · exact FacP26.primeP22842393436862454348268511

private theorem hprime_12918 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (367, 1), (474319, 1), (130710444061, 1), (112516451096363, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP5.primeP474319
  · exact FacP14.primeP130710444061
  · exact FacP18.primeP112516451096363

private theorem hprime_12919 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (39706007953043, 1), (1056895404399681733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP17.primeP39706007953043
  · exact FacP21.primeP1056895404399681733

private theorem hprime_12920 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (53932182653, 1), (29437215521942931331513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP53932182653
  · exact FacP24.primeP29437215521942931331513

private theorem hprime_12921 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (43, 1), (53, 1), (396541, 1), (10317781, 1), (847411399, 1), (1009781411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP5.primeP396541
  · exact FacP8.primeP10317781
  · exact FacP11.primeP847411399
  · exact FacP11.primeP1009781411

private theorem hprime_12922 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (26249, 1), (7499803156458053479514252857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP26249
  · exact FacP27.primeP7499803156458053479514252857

private theorem hprime_12923 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53033088426252185854866420669361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP29.primeP53033088426252185854866420669361

private theorem hprime_12924 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (193603, 1), (9438136553, 1), (1400506797716547421, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP193603
  · exact FacP13.primeP9438136553
  · exact FacP21.primeP1400506797716547421

private theorem hprime_12925 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (4235501379558927343156318286927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP29.primeP4235501379558927343156318286927

private theorem hprime_12926 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (3836302857670632116799112030217, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP3836302857670632116799112030217

private theorem hprime_12927 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (32099, 1), (1919839, 1), (278659412310093052181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP2.primeP32099
  · exact FacP6.primeP1919839
  · exact FacP23.primeP278659412310093052181

private theorem hprime_12928 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (167, 1), (991, 1), (102373943201928883207699547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP167
  · exact FacP0.primeP991
  · exact FacP26.primeP102373943201928883207699547

private theorem hprime_12929 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (134564119, 1), (1594610717027, 1), (11922027795803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP134564119
  · exact FacP15.primeP1594610717027
  · exact FacP16.primeP11922027795803

private theorem hprime_12930 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (149, 1), (903621877384839601330364265619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP28.primeP903621877384839601330364265619

private theorem hprime_12931 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (1483, 1), (8714825948249, 1), (375533640653471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1483
  · exact FacP16.primeP8714825948249
  · exact FacP18.primeP375533640653471

private theorem hprime_12932 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (2844868934386958270900617074011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP2844868934386958270900617074011

private theorem hprime_12933 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (281, 1), (14177, 1), (9580852674263939099103521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP281
  · exact FacP1.primeP14177
  · exact FacP26.primeP9580852674263939099103521

private theorem hprime_12934 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1621, 1), (1577508314596003502548651495579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1621
  · exact FacP28.primeP1577508314596003502548651495579

private theorem hprime_12935 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (56239, 1), (382074181915918003533946049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP2.primeP56239
  · exact FacP27.primeP382074181915918003533946049

private theorem hprime_12936 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (113, 1), (229, 1), (8087, 1), (642965325347722893662089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP229
  · exact FacP0.primeP8087
  · exact FacP25.primeP642965325347722893662089

private theorem hprime_12937 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (62339233426880405748118763875399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP29.primeP62339233426880405748118763875399

private theorem hprime_12938 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11807, 1), (262733, 1), (823903163054064751096489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP11807
  · exact FacP4.primeP262733
  · exact FacP25.primeP823903163054064751096489

private theorem hprime_12939 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (364978922525630457313707172044377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP364978922525630457313707172044377

private theorem hprime_12940 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (168677539, 1), (2162984687592796482847433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP168677539
  · exact FacP25.primeP2162984687592796482847433

private theorem hprime_12941 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2087, 1), (58237, 1), (724522528649318570356309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP2087
  · exact FacP2.primeP58237
  · exact FacP25.primeP724522528649318570356309

private theorem hprime_12942 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2393315698394857, 1), (152407371560610511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP2393315698394857
  · exact FacP20.primeP152407371560610511

private theorem hprime_12943 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (150192276332120912887533316671127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP150192276332120912887533316671127

private theorem hprime_12944 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (43702639, 1), (4493509344888988109363677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP43702639
  · exact FacP26.primeP4493509344888988109363677

private theorem hprime_12945 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (150148293038432910555461186044877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP150148293038432910555461186044877

private theorem hprime_12946 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4744183, 1), (11907893051, 1), (45173439881348633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP4744183
  · exact FacP13.primeP11907893051
  · exact FacP20.primeP45173439881348633

private theorem hprime_12947 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (941, 1), (3833, 1), (592429, 1), (742806329384813035207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP941
  · exact FacP0.primeP3833
  · exact FacP5.primeP592429
  · exact FacP23.primeP742806329384813035207

private theorem hprime_12948 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (641, 1), (111101699, 1), (666872863, 1), (2336065452299, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP641
  · exact FacP10.primeP111101699
  · exact FacP11.primeP666872863
  · exact FacP16.primeP2336065452299

private theorem hprime_12949 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (25362581, 1), (3170490721, 1), (31731072207253789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP25362581
  · exact FacP12.primeP3170490721
  · exact FacP20.primeP31731072207253789

private theorem hprime_12950 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (137117, 1), (160639, 1), (1166663, 1), (99287484612801911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP137117
  · exact FacP3.primeP160639
  · exact FacP6.primeP1166663
  · exact FacP20.primeP99287484612801911

private theorem hprime_12951 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (12567279711541007649646362942613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP12567279711541007649646362942613

private theorem hprime_12952 : ∀ q e, (q, e) ∈ [(5, 2), (13, 1), (23, 1), (173, 1), (9749, 1), (32843, 1), (161599523854843617203, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP173
  · exact FacP1.primeP9749
  · exact FacP2.primeP32843
  · exact FacP23.primeP161599523854843617203

private theorem hprime_12953 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (719, 1), (3347, 1), (2556149, 1), (13377268119487450667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP719
  · exact FacP0.primeP3347
  · exact FacP6.primeP2556149
  · exact FacP22.primeP13377268119487450667

private theorem hprime_12954 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2447, 1), (1042457694441160932792441384037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2447
  · exact FacP28.primeP1042457694441160932792441384037

private theorem hprime_12955 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (136453, 1), (266711, 1), (70088366181012652850623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP136453
  · exact FacP4.primeP266711
  · exact FacP24.primeP70088366181012652850623

private theorem hprime_12956 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (7682359, 1), (19527384987358519566994313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP7.primeP7682359
  · exact FacP26.primeP19527384987358519566994313

private theorem hprime_12957 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (146520707, 1), (13013532229, 1), (191067967687309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP146520707
  · exact FacP13.primeP13013532229
  · exact FacP18.primeP191067967687309

private theorem hprime_12958 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (254197, 1), (375773, 1), (426007, 1), (62651666914269127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP254197
  · exact FacP4.primeP375773
  · exact FacP5.primeP426007
  · exact FacP20.primeP62651666914269127

private theorem hprime_12959 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (859, 1), (309109, 1), (47295742075223537680063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP859
  · exact FacP4.primeP309109
  · exact FacP24.primeP47295742075223537680063

private theorem hprime_12960 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4297, 1), (13291, 1), (306643, 1), (145563286911995236519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4297
  · exact FacP1.primeP13291
  · exact FacP4.primeP306643
  · exact FacP23.primeP145563286911995236519

private theorem hprime_12961 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1587093049614069588209863673696639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1587093049614069588209863673696639

private theorem hprime_12962 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1223, 1), (2083755088601964954579872458733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1223
  · exact FacP28.primeP2083755088601964954579872458733

private theorem hprime_12963 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (697967, 1), (58063997, 1), (107119037, 1), (3073327333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP5.primeP697967
  · exact FacP9.primeP58063997
  · exact FacP9.primeP107119037
  · exact FacP12.primeP3073327333

private theorem hprime_12964 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (277, 1), (431, 1), (495923, 1), (2242763, 1), (618987489847003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP431
  · exact FacP5.primeP495923
  · exact FacP6.primeP2242763
  · exact FacP18.primeP618987489847003

private theorem hprime_12965 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (383, 1), (1793497118521, 1), (86261170314068591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP15.primeP1793497118521
  · exact FacP20.primeP86261170314068591

private theorem hprime_12966 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (157, 1), (733, 1), (1831, 1), (12541, 1), (402341, 1), (342288169128007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP733
  · exact FacP0.primeP1831
  · exact FacP1.primeP12541
  · exact FacP5.primeP402341
  · exact FacP18.primeP342288169128007

private theorem hprime_12967 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2547377906406707923491467672779339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2547377906406707923491467672779339

private theorem hprime_12968 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (569, 1), (599, 1), (1283171, 1), (74072137159, 1), (78622610771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP569
  · exact FacP0.primeP599
  · exact FacP6.primeP1283171
  · exact FacP14.primeP74072137159
  · exact FacP14.primeP78622610771

private theorem hprime_12969 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (19809733, 1), (128563407379754071473395573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP19809733
  · exact FacP26.primeP128563407379754071473395573

private theorem hprime_12970 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (353264232303967954950508158333407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP29.primeP353264232303967954950508158333407

private theorem hprime_12971 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (61, 1), (197, 1), (6487971868181, 1), (90474010621597, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP197
  · exact FacP16.primeP6487971868181
  · exact FacP17.primeP90474010621597

private theorem hprime_12972 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (184733, 1), (225399156803, 1), (6153869047682593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP184733
  · exact FacP14.primeP225399156803
  · exact FacP19.primeP6153869047682593

private theorem hprime_12973 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (487, 1), (3641629, 1), (84763531, 1), (16938692656699603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP487
  · exact FacP7.primeP3641629
  · exact FacP9.primeP84763531
  · exact FacP20.primeP16938692656699603

private theorem hprime_12974 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (1153, 1), (5857306863229217531356197719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP1153
  · exact FacP27.primeP5857306863229217531356197719

private theorem hprime_12975 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (24239, 1), (1260401, 1), (14618999359, 1), (247817675843, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP1.primeP24239
  · exact FacP6.primeP1260401
  · exact FacP13.primeP14618999359
  · exact FacP14.primeP247817675843

private theorem hprime_12976 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (151, 1), (20753, 1), (163741, 1), (5160638449, 1), (7228086829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP1.primeP20753
  · exact FacP4.primeP163741
  · exact FacP12.primeP5160638449
  · exact FacP12.primeP7228086829

private theorem hprime_12977 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (947, 1), (1621, 1), (87013, 1), (19055994191881499000989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP947
  · exact FacP0.primeP1621
  · exact FacP3.primeP87013
  · exact FacP24.primeP19055994191881499000989

private theorem hprime_12978 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (347, 1), (96984241, 1), (2439728058981667994207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP9.primeP96984241
  · exact FacP23.primeP2439728058981667994207

private theorem hprime_12979 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (6265921, 1), (567796541303, 1), (1457025382133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP7.primeP6265921
  · exact FacP15.primeP567796541303
  · exact FacP15.primeP1457025382133

private theorem hprime_12980 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (31, 1), (59, 1), (10043417, 1), (19281029095589954027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP59
  · exact FacP8.primeP10043417
  · exact FacP22.primeP19281029095589954027

private theorem hprime_12981 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (2789, 1), (87959, 1), (3342341, 1), (58563345840295343, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2789
  · exact FacP3.primeP87959
  · exact FacP7.primeP3342341
  · exact FacP20.primeP58563345840295343

private theorem hprime_12982 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (83, 1), (1223, 1), (822786768505190983021756829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP1223
  · exact FacP27.primeP822786768505190983021756829

private theorem hprime_12983 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (3617, 1), (1398708904342552543558846789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP503
  · exact FacP0.primeP3617
  · exact FacP27.primeP1398708904342552543558846789

private theorem hprime_12984 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (379, 1), (15493, 1), (42943, 1), (27020111, 1), (21966745820057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP1.primeP15493
  · exact FacP2.primeP42943
  · exact FacP8.primeP27020111
  · exact FacP17.primeP21966745820057

private theorem hprime_12985 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (31, 2), (51270453019167652810119539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP26.primeP51270453019167652810119539

private theorem hprime_12986 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2542986226548754071406045938410339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2542986226548754071406045938410339

private theorem hprime_12987 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (4049, 1), (5126267731027, 1), (3951807375092453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP4049
  · exact FacP16.primeP5126267731027
  · exact FacP19.primeP3951807375092453

private theorem hprime_12988 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2339, 1), (153247, 1), (186792957443, 1), (23699232216131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2339
  · exact FacP3.primeP153247
  · exact FacP14.primeP186792957443
  · exact FacP17.primeP23699232216131

private theorem hprime_12989 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (383, 1), (479, 1), (45821568641, 1), (302463026123065897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP0.primeP479
  · exact FacP14.primeP45821568641
  · exact FacP21.primeP302463026123065897

private theorem hprime_12990 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (229, 1), (811, 1), (61935257543580406423653091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP0.primeP811
  · exact FacP26.primeP61935257543580406423653091

private theorem hprime_12991 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (26485113271, 1), (95967622342994892500359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP26485113271
  · exact FacP24.primeP95967622342994892500359

private theorem hprime_12992 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (359, 1), (439, 1), (569, 1), (631, 1), (581377, 1), (5669659, 1), (114497693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP0.primeP439
  · exact FacP0.primeP569
  · exact FacP0.primeP631
  · exact FacP5.primeP581377
  · exact FacP7.primeP5669659
  · exact FacP10.primeP114497693

private theorem hprime_12993 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (35202432319, 1), (45073919437210882096111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP35202432319
  · exact FacP24.primeP45073919437210882096111

private theorem hprime_12994 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (1123, 1), (33772213124934706972755704179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP1123
  · exact FacP28.primeP33772213124934706972755704179

private theorem hprime_12995 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2540660172431544321952242672209809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2540660172431544321952242672209809

private theorem hprime_12996 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (53, 1), (5813767265098463957136781185547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP5813767265098463957136781185547

private theorem hprime_12997 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11417295622979, 1), (222515788739364496721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP11417295622979
  · exact FacP23.primeP222515788739364496721

private theorem hprime_12998 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (43, 1), (53, 1), (23143, 1), (25526749, 1), (591730223225082731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP1.primeP23143
  · exact FacP8.primeP25526749
  · exact FacP21.primeP591730223225082731

private theorem hprime_12999 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (48761, 1), (218623, 1), (378809, 1), (7067695365062063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP2.primeP48761
  · exact FacP4.primeP218623
  · exact FacP4.primeP378809
  · exact FacP19.primeP7067695365062063

private theorem hprime_13000 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (619, 1), (652081, 1), (3220499, 1), (1953771156775783199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP619
  · exact FacP5.primeP652081
  · exact FacP7.primeP3220499
  · exact FacP21.primeP1953771156775783199

private theorem hprime_13001 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (83, 1), (797, 1), (240953, 1), (12453010189, 1), (190959448831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP83
  · exact FacP0.primeP797
  · exact FacP4.primeP240953
  · exact FacP13.primeP12453010189
  · exact FacP14.primeP190959448831

private theorem hprime_13002 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1765304580601979, 1), (205506876310008863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP1765304580601979
  · exact FacP20.primeP205506876310008863

private theorem hprime_13003 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (6104572302209, 1), (3816210282832314919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP16.primeP6104572302209
  · exact FacP21.primeP3816210282832314919

private theorem hprime_13004 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (499, 1), (691, 1), (863, 1), (24692333, 1), (26583010701337513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP499
  · exact FacP0.primeP691
  · exact FacP0.primeP863
  · exact FacP8.primeP24692333
  · exact FacP20.primeP26583010701337513

private theorem hprime_13005 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (253281683, 1), (10024038590365560739463323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP253281683
  · exact FacP26.primeP10024038590365560739463323

private theorem hprime_13006 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (379, 1), (5916077, 1), (5866798474164759102131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP0.primeP379
  · exact FacP7.primeP5916077
  · exact FacP24.primeP5866798474164759102131

private theorem hprime_13007 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (15649, 1), (3564529, 1), (6110166739, 1), (35237124033197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP15649
  · exact FacP7.primeP3564529
  · exact FacP12.primeP6110166739
  · exact FacP17.primeP35237124033197

private theorem hprime_13008 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1619243, 1), (883849297, 1), (253364446672986247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1619243
  · exact FacP11.primeP883849297
  · exact FacP21.primeP253364446672986247

private theorem hprime_13009 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3329, 1), (25171, 1), (30288807590685147091053251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3329
  · exact FacP1.primeP25171
  · exact FacP26.primeP30288807590685147091053251

private theorem hprime_13010 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (719, 1), (883, 1), (3997254688132518362318544257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP719
  · exact FacP0.primeP883
  · exact FacP27.primeP3997254688132518362318544257

private theorem hprime_13011 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2585969, 1), (981342472419700601247058531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2585969
  · exact FacP27.primeP981342472419700601247058531

private theorem hprime_13012 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (124567, 1), (107868379, 1), (188836834836415795663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP124567
  · exact FacP9.primeP107868379
  · exact FacP23.primeP188836834836415795663

private theorem hprime_13013 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (227011, 1), (1074229679, 1), (47948230259597893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP4.primeP227011
  · exact FacP11.primeP1074229679
  · exact FacP20.primeP47948230259597893

private theorem hprime_13014 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (347, 1), (562387925175850218368411681569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP28.primeP562387925175850218368411681569

private theorem hprime_13015 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (24671, 1), (14688805870209777704502488597, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP24671
  · exact FacP27.primeP14688805870209777704502488597

private theorem hprime_13016 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (806371, 1), (3145783843769379144361947809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP806371
  · exact FacP27.primeP3145783843769379144361947809

private theorem hprime_13017 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (43037, 1), (1678219, 1), (2707037, 1), (1853258001535307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP43037
  · exact FacP6.primeP1678219
  · exact FacP6.primeP2707037
  · exact FacP19.primeP1853258001535307

private theorem hprime_13018 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (53239, 1), (1917363431, 1), (31524652563145207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP2.primeP53239
  · exact FacP12.primeP1917363431
  · exact FacP20.primeP31524652563145207

private theorem hprime_13019 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2536186610572806034116343168922389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2536186610572806034116343168922389

private theorem hprime_13020 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (363989, 1), (53175188569565158028118721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP4.primeP363989
  · exact FacP26.primeP53175188569565158028118721

private theorem hprime_13021 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (75824053, 1), (1477284271, 1), (22633539519403993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP75824053
  · exact FacP11.primeP1477284271
  · exact FacP20.primeP22633539519403993

private theorem hprime_13022 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2535090750820011428493833339170139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2535090750820011428493833339170139

private theorem hprime_13023 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (18561209, 1), (19509748278067181677444103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP18561209
  · exact FacP26.primeP19509748278067181677444103

private theorem hprime_13024 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (66746623, 1), (37976869327397505434254433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP66746623
  · exact FacP26.primeP37976869327397505434254433

private theorem hprime_13025 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2534477172795281837496011255170639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2534477172795281837496011255170639

private theorem hprime_13026 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (6521, 1), (3093317, 1), (3619280663, 1), (846668880989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP6521
  · exact FacP7.primeP3093317
  · exact FacP12.primeP3619280663
  · exact FacP15.primeP846668880989

private theorem hprime_13027 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (409702421, 1), (7508643371, 1), (823769689220399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP409702421
  · exact FacP12.primeP7508643371
  · exact FacP18.primeP823769689220399

private theorem hprime_13028 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (25309, 1), (43037, 1), (2326222476431519360910583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP25309
  · exact FacP2.primeP43037
  · exact FacP25.primeP2326222476431519360910583

private theorem hprime_13029 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (1051, 1), (1041764081, 1), (47225603478449960611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1051
  · exact FacP11.primeP1041764081
  · exact FacP22.primeP47225603478449960611

private theorem hprime_13030 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (232207, 1), (25679881987, 1), (18472875481802327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP4.primeP232207
  · exact FacP13.primeP25679881987
  · exact FacP20.primeP18472875481802327

private theorem hprime_13031 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (25799, 1), (514102083477591491741977801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP1.primeP25799
  · exact FacP27.primeP514102083477591491741977801

private theorem hprime_13032 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8752689013, 1), (138369861499, 1), (2091606897397, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP8752689013
  · exact FacP14.primeP138369861499
  · exact FacP16.primeP2091606897397

private theorem hprime_13033 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (7842473065064874710683939019443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP7842473065064874710683939019443

private theorem hprime_13034 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (47, 1), (761, 1), (637000703, 1), (15058022384071122319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP761
  · exact FacP11.primeP637000703
  · exact FacP22.primeP15058022384071122319

private theorem hprime_13035 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (149, 1), (2393, 1), (9473, 1), (18287318525487833528089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP2393
  · exact FacP1.primeP9473
  · exact FacP24.primeP18287318525487833528089

private theorem hprime_13036 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2237, 1), (34667, 1), (4664472010478049509422603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2237
  · exact FacP2.primeP34667
  · exact FacP26.primeP4664472010478049509422603

private theorem hprime_13037 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (191, 1), (576267195946644684262848514313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP28.primeP576267195946644684262848514313

private theorem hprime_13038 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (1217, 1), (3581, 1), (13505682818626897746983899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP1217
  · exact FacP0.primeP3581
  · exact FacP26.primeP13505682818626897746983899

private theorem hprime_13039 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (131, 1), (263, 1), (11027, 1), (183089, 1), (295433, 1), (9470830853749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP263
  · exact FacP1.primeP11027
  · exact FacP4.primeP183089
  · exact FacP4.primeP295433
  · exact FacP16.primeP9470830853749

private theorem hprime_13040 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1493, 1), (2005183, 1), (5948429, 1), (305968391, 1), (464260529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1493
  · exact FacP6.primeP2005183
  · exact FacP7.primeP5948429
  · exact FacP10.primeP305968391
  · exact FacP11.primeP464260529

private theorem hprime_13041 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (661, 1), (1118366996267, 1), (3421851119878064857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP661
  · exact FacP15.primeP1118366996267
  · exact FacP21.primeP3421851119878064857

private theorem hprime_13042 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (19, 1), (29, 1), (31, 1), (53, 1), (113, 1), (10042187, 1), (40161883, 1), (249898823231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP8.primeP10042187
  · exact FacP9.primeP40161883
  · exact FacP14.primeP249898823231

private theorem hprime_13043 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (4493, 1), (3196707407, 1), (3321860477550428153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4493
  · exact FacP12.primeP3196707407
  · exact FacP21.primeP3321860477550428153

private theorem hprime_13044 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (7602937, 1), (93576991, 1), (273369535338588179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP7602937
  · exact FacP9.primeP93576991
  · exact FacP21.primeP273369535338588179

private theorem hprime_13045 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (313842643, 1), (60566883723556883719931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP10.primeP313842643
  · exact FacP24.primeP60566883723556883719931

private theorem hprime_13046 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3899653, 1), (406716401675308066924796663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3899653
  · exact FacP27.primeP406716401675308066924796663

private theorem hprime_13047 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (367, 1), (108257707, 1), (3742720683817393587143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP10.primeP108257707
  · exact FacP24.primeP3742720683817393587143

private theorem hprime_13048 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (146709161, 1), (947652859, 1), (7670302371943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP10.primeP146709161
  · exact FacP11.primeP947652859
  · exact FacP16.primeP7670302371943

private theorem hprime_13049 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2988877, 1), (26438021, 1), (31987413464284755767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP2988877
  · exact FacP8.primeP26438021
  · exact FacP22.primeP31987413464284755767

private theorem hprime_13050 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (91735841, 1), (5028310211, 1), (176760730325489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP9.primeP91735841
  · exact FacP12.primeP5028310211
  · exact FacP18.primeP176760730325489

private theorem hprime_13051 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (53301450869, 1), (3647254323578565133037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP53301450869
  · exact FacP24.primeP3647254323578565133037

private theorem hprime_13052 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (77911423, 1), (661978209644479630650557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP77911423
  · exact FacP25.primeP661978209644479630650557

private theorem hprime_13053 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (677, 1), (1749231168283, 1), (18881820470365123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP677
  · exact FacP15.primeP1749231168283
  · exact FacP20.primeP18881820470365123

private theorem hprime_13054 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (40423, 1), (2335153, 1), (24770292637, 1), (1080570429863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP40423
  · exact FacP6.primeP2335153
  · exact FacP13.primeP24770292637
  · exact FacP15.primeP1080570429863

private theorem hprime_13055 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (13832395757, 1), (797549419364642420363, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP13.primeP13832395757
  · exact FacP23.primeP797549419364642420363

private theorem hprime_13056 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2202109180319, 1), (1147054220039103989231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP2202109180319
  · exact FacP23.primeP1147054220039103989231

private theorem hprime_13057 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6311, 1), (301831, 1), (5398873, 1), (17420573, 1), (14098980251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6311
  · exact FacP4.primeP301831
  · exact FacP7.primeP5398873
  · exact FacP8.primeP17420573
  · exact FacP13.primeP14098980251

private theorem hprime_13058 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (241, 1), (69406271590188046388617289999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP241
  · exact FacP28.primeP69406271590188046388617289999

private theorem hprime_13059 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (255517, 1), (83063628560728770624768143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP4.primeP255517
  · exact FacP26.primeP83063628560728770624768143

private theorem hprime_13060 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (16081815191226636972000643478627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP29.primeP16081815191226636972000643478627

private theorem hprime_13061 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (18947, 1), (522991982767, 1), (1254976166129747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP18947
  · exact FacP15.primeP522991982767
  · exact FacP19.primeP1254976166129747

private theorem hprime_13062 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (17597, 1), (64513, 1), (18605507, 1), (214559033049281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP1.primeP17597
  · exact FacP2.primeP64513
  · exact FacP8.primeP18605507
  · exact FacP18.primeP214559033049281

private theorem hprime_13063 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (89, 1), (227, 1), (31676753597, 1), (13647951856286911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP227
  · exact FacP13.primeP31676753597
  · exact FacP19.primeP13647951856286911

private theorem hprime_13064 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (641, 1), (5479, 1), (718649908983614180585624851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP641
  · exact FacP0.primeP5479
  · exact FacP27.primeP718649908983614180585624851

private theorem hprime_13065 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (18797, 1), (56519, 1), (7485713083, 1), (317322095426461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP18797
  · exact FacP2.primeP56519
  · exact FacP12.primeP7485713083
  · exact FacP18.primeP317322095426461

private theorem hprime_13066 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (67, 1), (521, 1), (607163761, 1), (7003685469695697301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP521
  · exact FacP11.primeP607163761
  · exact FacP22.primeP7003685469695697301

private theorem hprime_13067 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (864861059117389, 1), (224426493638135927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP864861059117389
  · exact FacP20.primeP224426493638135927

private theorem hprime_13068 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (55381, 1), (45557288554946593088336084039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP55381
  · exact FacP28.primeP45557288554946593088336084039

private theorem hprime_13069 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (61, 1), (593, 1), (1361, 1), (9551, 1), (173045412684061358723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP593
  · exact FacP0.primeP1361
  · exact FacP1.primeP9551
  · exact FacP23.primeP173045412684061358723

private theorem hprime_13070 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (947, 1), (1949, 1), (10672531, 1), (614241941, 1), (208459643393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP947
  · exact FacP0.primeP1949
  · exact FacP8.primeP10672531
  · exact FacP11.primeP614241941
  · exact FacP14.primeP208459643393

private theorem hprime_13071 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (379, 1), (751, 1), (38289481, 1), (144060437, 1), (4550981951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP0.primeP379
  · exact FacP0.primeP751
  · exact FacP9.primeP38289481
  · exact FacP10.primeP144060437
  · exact FacP12.primeP4550981951

private theorem hprime_13072 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (218123033, 1), (454395379, 1), (1957443931322549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP218123033
  · exact FacP11.primeP454395379
  · exact FacP19.primeP1957443931322549

private theorem hprime_13073 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (227, 1), (229, 1), (545621, 1), (679498909, 1), (18694175393221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP0.primeP229
  · exact FacP5.primeP545621
  · exact FacP11.primeP679498909
  · exact FacP17.primeP18694175393221

private theorem hprime_13074 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (32390783, 1), (814962510997, 1), (60072144098539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP32390783
  · exact FacP15.primeP814962510997
  · exact FacP17.primeP60072144098539

private theorem hprime_13075 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (479, 1), (953, 1), (2749, 1), (88861, 1), (785579, 1), (28785485770247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP479
  · exact FacP0.primeP953
  · exact FacP0.primeP2749
  · exact FacP3.primeP88861
  · exact FacP5.primeP785579
  · exact FacP17.primeP28785485770247

private theorem hprime_13076 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (21839989, 1), (115444344201267444122270201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP21839989
  · exact FacP26.primeP115444344201267444122270201

private theorem hprime_13077 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (1588242463, 1), (3717429593254863529039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP11.primeP1588242463
  · exact FacP24.primeP3717429593254863529039

private theorem hprime_13078 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (107, 1), (8837, 1), (3184895693821, 1), (12491968858793, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP107
  · exact FacP0.primeP8837
  · exact FacP16.primeP3184895693821
  · exact FacP16.primeP12491968858793

private theorem hprime_13079 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (774017, 1), (2649250659229, 1), (13809830008267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP5.primeP774017
  · exact FacP16.primeP2649250659229
  · exact FacP17.primeP13809830008267

private theorem hprime_13080 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (2776510442843999, 1), (9973230967909351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP2776510442843999
  · exact FacP19.primeP9973230967909351

private theorem hprime_13081 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (197, 1), (79528997, 1), (1552370021, 1), (2409258995567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP9.primeP79528997
  · exact FacP11.primeP1552370021
  · exact FacP16.primeP2409258995567

private theorem hprime_13082 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1404071, 1), (29007133, 1), (61861785772592303513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1404071
  · exact FacP9.primeP29007133
  · exact FacP22.primeP61861785772592303513

private theorem hprime_13083 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1114937, 1), (1359641781877847361321749407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1114937
  · exact FacP27.primeP1359641781877847361321749407

private theorem hprime_13084 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (25097, 1), (1073435183, 1), (7191835698599082253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP25097
  · exact FacP11.primeP1073435183
  · exact FacP22.primeP7191835698599082253

private theorem hprime_13085 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (2099, 1), (19669156683811612605908851231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP2099
  · exact FacP27.primeP19669156683811612605908851231

private theorem hprime_13086 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (31758157, 1), (6846635834423420959838011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP31758157
  · exact FacP26.primeP6846635834423420959838011

private theorem hprime_13087 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (83, 1), (705453604877350071347274273811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP28.primeP705453604877350071347274273811

private theorem hprime_13088 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1483, 1), (1697691542371911665975031260173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1483
  · exact FacP28.primeP1697691542371911665975031260173

private theorem hprime_13089 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (733, 1), (38299, 1), (48271, 1), (133725671, 1), (13893123960787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP733
  · exact FacP2.primeP38299
  · exact FacP2.primeP48271
  · exact FacP10.primeP133725671
  · exact FacP17.primeP13893123960787

private theorem hprime_13090 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (675194837351, 1), (2348259745590167794939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP675194837351
  · exact FacP23.primeP2348259745590167794939

private theorem hprime_13091 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1987, 1), (12601, 1), (14363286030834997042374271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1987
  · exact FacP1.primeP12601
  · exact FacP26.primeP14363286030834997042374271

private theorem hprime_13092 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (33029, 1), (248041, 1), (307249099397901381502451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP33029
  · exact FacP4.primeP248041
  · exact FacP25.primeP307249099397901381502451

private theorem hprime_13093 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (51419, 1), (32112673, 1), (143014841, 1), (35639907223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP2.primeP51419
  · exact FacP9.primeP32112673
  · exact FacP10.primeP143014841
  · exact FacP13.primeP35639907223

private theorem hprime_13094 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (77041900640843, 1), (142627695056486287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP17.primeP77041900640843
  · exact FacP20.primeP142627695056486287

private theorem hprime_13095 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (571657, 1), (41130512883483442801008761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP5.primeP571657
  · exact FacP26.primeP41130512883483442801008761

private theorem hprime_13096 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (219983, 1), (601880894343763966521427807, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP4.primeP219983
  · exact FacP27.primeP601880894343763966521427807

private theorem hprime_13097 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (15349, 1), (807350427903467533632441497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP15349
  · exact FacP27.primeP807350427903467533632441497

private theorem hprime_13098 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (21136762969156457832070624586911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP21136762969156457832070624586911

private theorem hprime_13099 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2515187478053304866477522702383189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2515187478053304866477522702383189

private theorem hprime_13100 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (47448954303111777149237086367663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP47448954303111777149237086367663

private theorem hprime_13101 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (780721, 1), (8110971914521121138117057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP397
  · exact FacP5.primeP780721
  · exact FacP26.primeP8110971914521121138117057

private theorem hprime_13102 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2513877930775563953219851617592489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2513877930775563953219851617592489

private theorem hprime_13103 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (550489, 1), (13796216661575395119117701, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP5.primeP550489
  · exact FacP26.primeP13796216661575395119117701

private theorem hprime_13104 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (148921, 1), (221203, 1), (104970997, 1), (3581040625223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP3.primeP148921
  · exact FacP4.primeP221203
  · exact FacP9.primeP104970997
  · exact FacP16.primeP3581040625223

private theorem hprime_13105 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (1051, 1), (7509559, 1), (1977997571913958530361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP1051
  · exact FacP7.primeP7509559
  · exact FacP23.primeP1977997571913958530361

private theorem hprime_13106 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1585324889267426461416201230156609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1585324889267426461416201230156609

private theorem hprime_13107 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (67, 1), (83, 1), (4007, 1), (31333, 1), (1994497, 1), (94986597028793, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP83
  · exact FacP0.primeP4007
  · exact FacP2.primeP31333
  · exact FacP6.primeP1994497
  · exact FacP17.primeP94986597028793

private theorem hprime_13108 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (157, 1), (467, 1), (1579, 1), (2912281711, 1), (122193068263379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP157
  · exact FacP0.primeP467
  · exact FacP0.primeP1579
  · exact FacP12.primeP2912281711
  · exact FacP18.primeP122193068263379

private theorem hprime_13109 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (116159, 1), (3090382933828104709158765953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP116159
  · exact FacP27.primeP3090382933828104709158765953

private theorem hprime_13110 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (979403, 1), (39090421, 1), (1600810871881432433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP5.primeP979403
  · exact FacP9.primeP39090421
  · exact FacP21.primeP1600810871881432433

private theorem hprime_13111 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (89, 1), (2753, 1), (4249897180153, 1), (344697176651237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP2753
  · exact FacP16.primeP4249897180153
  · exact FacP18.primeP344697176651237

private theorem hprime_13112 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (839, 1), (2111, 1), (163771, 1), (482803, 1), (17938780352728507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP839
  · exact FacP0.primeP2111
  · exact FacP4.primeP163771
  · exact FacP5.primeP482803
  · exact FacP20.primeP17938780352728507

private theorem hprime_13113 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (439, 1), (22422893, 1), (5934961474498896006049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP439
  · exact FacP8.primeP22422893
  · exact FacP24.primeP5934961474498896006049

private theorem hprime_13114 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (349, 1), (349406120724516936878072599957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP28.primeP349406120724516936878072599957

private theorem hprime_13115 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (229, 1), (307, 1), (1657, 1), (142806041915296670958779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP229
  · exact FacP0.primeP307
  · exact FacP0.primeP1657
  · exact FacP25.primeP142806041915296670958779

private theorem hprime_13116 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (67, 1), (94693, 1), (6490110974583604629273029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP67
  · exact FacP3.primeP94693
  · exact FacP26.primeP6490110974583604629273029

private theorem hprime_13117 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1061, 1), (124585624534799940251589009971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP1061
  · exact FacP28.primeP124585624534799940251589009971

private theorem hprime_13118 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (804619, 1), (40244341, 1), (192444982705001057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP5.primeP804619
  · exact FacP9.primeP40244341
  · exact FacP20.primeP192444982705001057

private theorem hprime_13119 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (241, 1), (811, 1), (2339, 1), (3202603, 1), (5975761656744721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP0.primeP811
  · exact FacP0.primeP2339
  · exact FacP7.primeP3202603
  · exact FacP19.primeP5975761656744721

private theorem hprime_13120 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (34217, 1), (76423, 1), (1084859, 1), (884991658516252831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP34217
  · exact FacP3.primeP76423
  · exact FacP6.primeP1084859
  · exact FacP21.primeP884991658516252831

private theorem hprime_13121 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1298039, 1), (44873889737, 1), (43099714368954163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1298039
  · exact FacP14.primeP44873889737
  · exact FacP20.primeP43099714368954163

private theorem hprime_13122 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1453, 1), (48017, 1), (4700659, 1), (53336831, 1), (143511472471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1453
  · exact FacP2.primeP48017
  · exact FacP7.primeP4700659
  · exact FacP9.primeP53336831
  · exact FacP14.primeP143511472471

private theorem hprime_13123 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (146829541, 1), (42422092760204970515743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP10.primeP146829541
  · exact FacP24.primeP42422092760204970515743

private theorem hprime_13124 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2510038559288510517110417607978809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2510038559288510517110417607978809

private theorem hprime_13125 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8713, 1), (308521, 1), (11308373, 1), (82563879833697371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8713
  · exact FacP4.primeP308521
  · exact FacP8.primeP11308373
  · exact FacP20.primeP82563879833697371

private theorem hprime_13126 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (797, 1), (6572467190623, 1), (4395179238457591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP797
  · exact FacP16.primeP6572467190623
  · exact FacP19.primeP4395179238457591

private theorem hprime_13127 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (89, 1), (909258119489004185182417918271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP28.primeP909258119489004185182417918271

private theorem hprime_13128 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (2633, 1), (193381, 1), (150964469791, 1), (2510345424701, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2633
  · exact FacP4.primeP193381
  · exact FacP14.primeP150964469791
  · exact FacP16.primeP2510345424701

private theorem hprime_13129 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (3253, 1), (48239, 1), (371742986504128073564789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP3253
  · exact FacP2.primeP48239
  · exact FacP25.primeP371742986504128073564789

private theorem hprime_13130 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2551, 1), (20731, 1), (5932202130739, 1), (7994551547201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2551
  · exact FacP1.primeP20731
  · exact FacP16.primeP5932202130739
  · exact FacP16.primeP7994551547201

private theorem hprime_13131 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 2), (53, 1), (941, 1), (4183974751057376113261169377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP941
  · exact FacP27.primeP4183974751057376113261169377

private theorem hprime_13132 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1019, 1), (6447547, 1), (381690774996865734147263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1019
  · exact FacP7.primeP6447547
  · exact FacP25.primeP381690774996865734147263

private theorem hprime_13133 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (19568250308902153, 1), (128146196567680513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP20.primeP19568250308902153
  · exact FacP20.primeP128146196567680513

private theorem hprime_13134 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (6197, 1), (18661, 1), (2777947351, 1), (16641756162743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP6197
  · exact FacP1.primeP18661
  · exact FacP12.primeP2777947351
  · exact FacP17.primeP16641756162743

private theorem hprime_13135 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3323, 1), (42533, 1), (663943261, 1), (26717442991676111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3323
  · exact FacP2.primeP42533
  · exact FacP11.primeP663943261
  · exact FacP20.primeP26717442991676111

private theorem hprime_13136 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (941, 1), (26741262343109, 1), (99631251838926961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP941
  · exact FacP17.primeP26741262343109
  · exact FacP20.primeP99631251838926961

private theorem hprime_13137 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (50378939549, 1), (138960480359, 1), (358074943649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP50378939549
  · exact FacP14.primeP138960480359
  · exact FacP15.primeP358074943649

private theorem hprime_13138 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (52361, 1), (47873064229730743231240223999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP52361
  · exact FacP28.primeP47873064229730743231240223999

private theorem hprime_13139 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (61, 1), (255210266031774957517603935479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP28.primeP255210266031774957517603935479

private theorem hprime_13140 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (17, 1), (31, 1), (37, 1), (337, 1), (613, 1), (581902421, 1), (204713341114913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP37
  · exact FacP0.primeP337
  · exact FacP0.primeP613
  · exact FacP11.primeP581902421
  · exact FacP18.primeP204713341114913

private theorem hprime_13141 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (907, 1), (4019, 1), (2039789624797887004950629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP0.primeP907
  · exact FacP0.primeP4019
  · exact FacP25.primeP2039789624797887004950629

private theorem hprime_13142 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1388479, 1), (62222920390234044408694549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP6.primeP1388479
  · exact FacP26.primeP62222920390234044408694549

private theorem hprime_13143 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (21397, 1), (7250863, 1), (3385589699, 1), (158808527299, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP1.primeP21397
  · exact FacP7.primeP7250863
  · exact FacP12.primeP3385589699
  · exact FacP14.primeP158808527299

private theorem hprime_13144 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3547, 1), (7056454723, 1), (100082206330298556769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3547
  · exact FacP12.primeP7056454723
  · exact FacP23.primeP100082206330298556769

private theorem hprime_13145 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2504938484211998892413295707384039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2504938484211998892413295707384039

private theorem hprime_13146 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (3323, 1), (3473334087618064446179445149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP3323
  · exact FacP27.primeP3473334087618064446179445149

private theorem hprime_13147 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (250007, 1), (4652317, 1), (89366213, 1), (1853492806199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP250007
  · exact FacP7.primeP4652317
  · exact FacP9.primeP89366213
  · exact FacP16.primeP1853492806199

private theorem hprime_13148 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (157, 1), (1117, 1), (172994537579, 1), (104357112422429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP157
  · exact FacP0.primeP1117
  · exact FacP14.primeP172994537579
  · exact FacP17.primeP104357112422429

private theorem hprime_13149 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (3673, 1), (52691, 1), (680981021483439116441567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP3673
  · exact FacP2.primeP52691
  · exact FacP25.primeP680981021483439116441567

private theorem hprime_13150 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2287, 1), (1449741822511, 1), (755234101158062837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2287
  · exact FacP15.primeP1449741822511
  · exact FacP21.primeP755234101158062837

private theorem hprime_13151 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9241, 1), (55995913, 1), (3062739340498157950933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP9241
  · exact FacP9.primeP55995913
  · exact FacP24.primeP3062739340498157950933

private theorem hprime_13152 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (1667, 1), (18092404401539178064287634819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP1667
  · exact FacP27.primeP18092404401539178064287634819

private theorem hprime_13153 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2053, 1), (13079766181777, 1), (93217699347286489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2053
  · exact FacP16.primeP13079766181777
  · exact FacP20.primeP93217699347286489

private theorem hprime_13154 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (53, 1), (167, 1), (3851, 1), (216877, 1), (3263418901, 1), (20602163279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP3851
  · exact FacP4.primeP216877
  · exact FacP12.primeP3263418901
  · exact FacP13.primeP20602163279

private theorem hprime_13155 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2657, 1), (150299, 1), (26550605021, 1), (7612410110573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP2657
  · exact FacP3.primeP150299
  · exact FacP13.primeP26550605021
  · exact FacP16.primeP7612410110573

private theorem hprime_13156 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (113, 1), (540052623979701137854058622923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP28.primeP540052623979701137854058622923

private theorem hprime_13157 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (3577068920620007, 1), (41143333607744531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP19.primeP3577068920620007
  · exact FacP20.primeP41143333607744531

private theorem hprime_13158 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (107, 1), (942247, 1), (6485867, 1), (6911279, 1), (79083802871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP5.primeP942247
  · exact FacP7.primeP6485867
  · exact FacP7.primeP6911279
  · exact FacP14.primeP79083802871

private theorem hprime_13159 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5897, 1), (103685325702757, 1), (4091138087369891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5897
  · exact FacP17.primeP103685325702757
  · exact FacP19.primeP4091138087369891

private theorem hprime_13160 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (80167, 1), (432749, 1), (72100484089753221333323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP80167
  · exact FacP5.primeP432749
  · exact FacP24.primeP72100484089753221333323

private theorem hprime_13161 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5119, 1), (488575674720358684600988554781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5119
  · exact FacP28.primeP488575674720358684600988554781

private theorem hprime_13162 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (67, 1), (11527, 1), (674017, 1), (184499573, 1), (970601856293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP1.primeP11527
  · exact FacP5.primeP674017
  · exact FacP10.primeP184499573
  · exact FacP15.primeP970601856293

private theorem hprime_13163 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (855857, 1), (38102093, 1), (1500579263, 1), (7300320229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP855857
  · exact FacP9.primeP38102093
  · exact FacP11.primeP1500579263
  · exact FacP12.primeP7300320229

private theorem hprime_13164 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1935614442551, 1), (41672855774681654189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP16.primeP1935614442551
  · exact FacP22.primeP41672855774681654189

private theorem hprime_13165 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (126953381, 1), (29528475398536202163857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP10.primeP126953381
  · exact FacP24.primeP29528475398536202163857

private theorem hprime_13166 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2500365909715922338737786191512589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2500365909715922338737786191512589

private theorem hprime_13167 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (207199, 1), (6670199, 1), (1809066123366754651159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP207199
  · exact FacP7.primeP6670199
  · exact FacP23.primeP1809066123366754651159

private theorem hprime_13168 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (252093817, 1), (267338968739, 1), (37097214651953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP252093817
  · exact FacP15.primeP267338968739
  · exact FacP17.primeP37097214651953

private theorem hprime_13169 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (109, 1), (5372771, 1), (46911234506223607980641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP7.primeP5372771
  · exact FacP24.primeP46911234506223607980641

private theorem hprime_13170 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (29569, 1), (3377303, 1), (168012885231991642673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP2.primeP29569
  · exact FacP7.primeP3377303
  · exact FacP23.primeP168012885231991642673

private theorem hprime_13171 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (4664431, 1), (6682597, 1), (535340917, 1), (1258834999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP7.primeP4664431
  · exact FacP7.primeP6682597
  · exact FacP11.primeP535340917
  · exact FacP11.primeP1258834999

private theorem hprime_13172 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (149, 1), (311, 1), (6679, 1), (10771, 1), (1291799, 1), (44647007956207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP311
  · exact FacP0.primeP6679
  · exact FacP1.primeP10771
  · exact FacP6.primeP1291799
  · exact FacP17.primeP44647007956207

private theorem hprime_13173 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1070513, 1), (2334613683741222193833525593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1070513
  · exact FacP27.primeP2334613683741222193833525593

private theorem hprime_13174 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 2), (53, 1), (988960721951225353008394901557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP28.primeP988960721951225353008394901557

private theorem hprime_13175 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (178215139369, 1), (14021983129231202702411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP178215139369
  · exact FacP24.primeP14021983129231202702411

private theorem hprime_13176 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (5347, 1), (1305803, 1), (2370140633160845335529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP5347
  · exact FacP6.primeP1305803
  · exact FacP23.primeP2370140633160845335529

private theorem hprime_13177 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (2129, 1), (222766409, 1), (63476469316468639043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP2129
  · exact FacP10.primeP222766409
  · exact FacP22.primeP63476469316468639043

private theorem hprime_13178 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (8293, 1), (4392853, 1), (14416417, 1), (77987560213393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP8293
  · exact FacP7.primeP4392853
  · exact FacP8.primeP14416417
  · exact FacP17.primeP77987560213393

private theorem hprime_13179 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (1109, 1), (21019, 1), (486341, 1), (2858623, 1), (10894524018877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP1109
  · exact FacP1.primeP21019
  · exact FacP5.primeP486341
  · exact FacP6.primeP2858623
  · exact FacP16.primeP10894524018877

private theorem hprime_13180 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2497537361725733994275944766508739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2497537361725733994275944766508739

private theorem hprime_13181 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (284413, 1), (68441756491, 1), (7547183638822519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP4.primeP284413
  · exact FacP14.primeP68441756491
  · exact FacP19.primeP7547183638822519

private theorem hprime_13182 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (4503593, 1), (6230639037356637346278107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP7.primeP4503593
  · exact FacP26.primeP6230639037356637346278107

private theorem hprime_13183 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (2297, 1), (4401762227, 1), (5040608286372266389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2297
  · exact FacP12.primeP4401762227
  · exact FacP22.primeP5040608286372266389

private theorem hprime_13184 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (356710263460668047421331017125687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP356710263460668047421331017125687

private theorem hprime_13185 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (41, 1), (53, 1), (7160680774487, 1), (274326893931239957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP16.primeP7160680774487
  · exact FacP21.primeP274326893931239957

private theorem hprime_13186 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1789, 1), (1255063, 1), (35866818720061488316567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1789
  · exact FacP6.primeP1255063
  · exact FacP24.primeP35866818720061488316567

private theorem hprime_13187 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (4796767, 1), (4774718045141884129212563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP7.primeP4796767
  · exact FacP26.primeP4774718045141884129212563

private theorem hprime_13188 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (8467, 1), (17669482109, 1), (314826225464425001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8467
  · exact FacP13.primeP17669482109
  · exact FacP21.primeP314826225464425001

private theorem hprime_13189 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (17573, 1), (634527420337, 1), (223831194091906889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP17573
  · exact FacP15.primeP634527420337
  · exact FacP20.primeP223831194091906889

private theorem hprime_13190 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (263, 1), (359, 1), (521, 1), (641, 1), (1153, 1), (5743, 1), (178401198911249, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP263
  · exact FacP0.primeP359
  · exact FacP0.primeP521
  · exact FacP0.primeP641
  · exact FacP0.primeP1153
  · exact FacP0.primeP5743
  · exact FacP18.primeP178401198911249

private theorem hprime_13191 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (831539, 1), (359433293, 1), (8349694480119693607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP831539
  · exact FacP10.primeP359433293
  · exact FacP22.primeP8349694480119693607

private theorem hprime_13192 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2522843073946499, 1), (989176303967359741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP2522843073946499
  · exact FacP21.primeP989176303967359741

private theorem hprime_13193 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (31, 1), (53, 1), (234660512113249150655187041333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP28.primeP234660512113249150655187041333

private theorem hprime_13194 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (41, 1), (53, 1), (859, 1), (4451, 1), (85487, 1), (14321217518493659201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP859
  · exact FacP0.primeP4451
  · exact FacP3.primeP85487
  · exact FacP22.primeP14321217518493659201

private theorem hprime_13195 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (34351, 1), (554130565207, 1), (131057258948851687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP34351
  · exact FacP15.primeP554130565207
  · exact FacP20.primeP131057258948851687

private theorem hprime_13196 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (227, 1), (180146820493524659254422072337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP227
  · exact FacP28.primeP180146820493524659254422072337

private theorem hprime_13197 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (241, 1), (14537, 1), (1518001497568915308085783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP241
  · exact FacP1.primeP14537
  · exact FacP25.primeP1518001497568915308085783

private theorem hprime_13198 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (2399, 1), (3628399, 1), (921219386518168494599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP0.primeP2399
  · exact FacP7.primeP3628399
  · exact FacP23.primeP921219386518168494599

private theorem hprime_13199 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (356231936202386718253517122826377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP356231936202386718253517122826377

def facTablePart_32 : List BandCFacEntry := [
  { C := 3380195, D := 1824768, P := 2339455696189, Q := 2166803358720, lo := 759230, hi := 1518458, k := 10415589977065, N0 := 62533643323694424475380158752116544535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (83649774031280790935076092048339, 1)], hprime := hprime_12800, heq := rfl },
  { C := 3380195, D := 1824768, P := 1788727351457, Q := 1656716705280, lo := 759334978, hi := 1518669954, k := 7962555965, N0 := 36557105853352108270055290936079223235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (584744299, 1), (7512186943, 1), (20300336429981, 1)], hprime := hprime_12801, heq := rfl },
  { C := 3380195, D := 1824768, P := 2339355716459, Q := 2166710757120, lo := 759336, hi := 1518668, k := 10413700566815, N0 := 62528298510754506136354787791676354785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2205563887, 1), (305495132443, 1), (3848268870799, 1)], hprime := hprime_12802, heq := rfl },
  { C := 3380195, D := 1824768, P := 2339215744837, Q := 2166581114880, lo := 759483, hi := 1518963, k := 10411055392465, N0 := 62520816156389279751758674937715218735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (406577, 1), (5336858017, 1), (1194837698296956421, 1)], hprime := hprime_12803, heq := rfl },
  { C := 3380195, D := 1824768, P := 2338935801593, Q := 2166321830400, lo := 759778, hi := 1519554, k := 10405765043765, N0 := 62505852790786134497704371947085900235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (83612599293420818922373802876119, 1)], hprime := hprime_12804, heq := rfl },
  { C := 3380195, D := 1824768, P := 2338915805647, Q := 2166303310080, lo := 759799, hi := 1519596, k := 10405387161715, N0 := 62504784047484241852778958606800793485, pe := [(5, 1), (7, 3), (13, 2), (53, 1), (227, 1), (554070039433, 1), (32351620266776017, 1)], hprime := hprime_12805, heq := rfl },
  { C := 3380195, D := 1824768, P := 2338755838079, Q := 2166155147520, lo := 759968, hi := 1519933, k := 10402364105315, N0 := 62496234429998237227695143162224336285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (640499, 1), (30904355147, 1), (878703131243747, 1)], hprime := hprime_12806, heq := rfl },
  { C := 3380195, D := 1824768, P := 2338735842133, Q := 2166136627200, lo := 759989, hi := 1519976, k := 10401986223265, N0 := 62495165768928628716349602641365328735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (43, 1), (53, 1), (1227212002957, 1), (99614873762992823, 1)], hprime := hprime_12807, heq := rfl },
  { C := 3380195, D := 1824768, P := 2338695850241, Q := 2166099586560, lo := 760032, hi := 1520060, k := 10401230459165, N0 := 62493028474200173071518479206122680035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (235307, 1), (80002229, 1), (5506520213, 1), (24999431531, 1)], hprime := hprime_12808, heq := rfl },
  { C := 3380195, D := 1824768, P := 2338635862403, Q := 2166044025600, lo := 760095, hi := 1520187, k := 10400096813015, N0 := 62489822600634393048921688069447122985, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (1847, 1), (3527, 1), (137144300407, 1), (18015488010053, 1)], hprime := hprime_12809, heq := rfl },
  { C := 3380195, D := 1824768, P := 2338335923213, Q := 2165766220800, lo := 760412, hi := 1520821, k := 10394428582265, N0 := 62473794466289754939635824677460825735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (941, 1), (1559, 1), (1393803378337, 1), (1266990523999063, 1)], hprime := hprime_12810, heq := rfl },
  { C := 3380195, D := 1824768, P := 2338315927267, Q := 2165747700480, lo := 760433, hi := 1520863, k := 10394050700215, N0 := 62472725997095476073309987401929382985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (31391, 1), (2662173437159115651189397459, 1)], hprime := hprime_12811, heq := rfl },
  { C := 3380195, D := 1824768, P := 2338135963753, Q := 2165581017600, lo := 760623, hi := 1521244, k := 10390649761765, N0 := 62463110185508386944276816019276894235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (359, 1), (555007098605912974264553947867, 1)], hprime := hprime_12812, heq := rfl },
  { C := 3380195, D := 1824768, P := 2338035984023, Q := 2165488416000, lo := 760729, hi := 1521455, k := 10388760351515, N0 := 62457768387752220169846781771127008485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1777, 1), (50441, 1), (41129861, 1), (702539648443939507, 1)], hprime := hprime_12813, heq := rfl },
  { C := 3380195, D := 1824768, P := 2337896012401, Q := 2165358773760, lo := 760877, hi := 1521752, k := 10386115177165, N0 := 62450290254644245975684140314372298035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (458194667761771, 1), (5651935072459424579, 1)], hprime := hprime_12814, heq := rfl },
  { C := 3380195, D := 1824768, P := 2337296134021, Q := 2164803164160, lo := 761513, hi := 1523024, k := 10374778715665, N0 := 62418246183743782904793548411937751535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (2024905879, 1), (67276881649755480815009, 1)], hprime := hprime_12815, heq := rfl },
  { C := 3380195, D := 1824768, P := 2337116170507, Q := 2164636481280, lo := 761704, hi := 1523406, k := 10371377777215, N0 := 62408634566003184588333890820016321985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2587959136056528492155666216878139, 1)], hprime := hprime_12816, heq := rfl },
  { C := 3380195, D := 1824768, P := 2336996194831, Q := 2164525359360, lo := 761832, hi := 1523661, k := 10369110484915, N0 := 62402227232004206378593483189199198285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (89230808170625245953074682647371, 1)], hprime := hprime_12817, heq := rfl },
  { C := 3380195, D := 1824768, P := 2336956202939, Q := 2164488318720, lo := 761874, hi := 1523746, k := 10368354720815, N0 := 62400091527099910649639900929527800785, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (29389, 1), (2592221839, 1), (693178216609208521, 1)], hprime := hprime_12818, heq := rfl },
  { C := 3380195, D := 1824768, P := 1831298720491, Q := 1696146466560, lo := 7618893, hi := 15237782, k := 812473440415, N0 := 38317922168828518553065803955558098785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (431, 1), (32625634838605841545077020453, 1)], hprime := hprime_12819, heq := rfl },
  { C := 3380195, D := 1824768, P := 2336656263749, Q := 2164210513920, lo := 762193, hi := 1524383, k := 10362686490065, N0 := 62384074905275051241536232257195391535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (24251, 1), (106673567971653720787309000559, 1)], hprime := hprime_12820, heq := rfl },
  { C := 3380195, D := 1824768, P := 2336456304289, Q := 2164025310720, lo := 762406, hi := 1524809, k := 10358907669565, N0 := 62373398299506869046965353412114052035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1153027, 1), (29416881713, 1), (2459882342361589, 1)], hprime := hprime_12821, heq := rfl },
  { C := 3380195, D := 1824768, P := 2336416312397, Q := 2163988270080, lo := 762449, hi := 1524894, k := 10358151905465, N0 := 62371263087996278119491008068999249735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (107, 1), (113, 1), (307, 1), (336832163, 1), (71332118787963211, 1)], hprime := hprime_12822, heq := rfl },
  { C := 3380195, D := 1824768, P := 2336396316451, Q := 2163969749760, lo := 762470, hi := 1524937, k := 10357774023415, N0 := 62370195495946363344683814200679531785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (7907, 1), (254657503, 1), (183494724987709435897, 1)], hprime := hprime_12823, heq := rfl },
  { C := 3380195, D := 1824768, P := 2336356324559, Q := 2163932709120, lo := 762512, hi := 1525022, k := 10357018259315, N0 := 62368060339257295172929384070515462285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (257, 1), (73571, 1), (7126069, 1), (36422902430854319, 1)], hprime := hprime_12824, heq := rfl },
  { C := 3380195, D := 1824768, P := 2336216352937, Q := 2163803066880, lo := 762662, hi := 1525320, k := 10354373084965, N0 := 62360587578658551039318433482932566235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (35141, 1), (73588307823314593063316429029, 1)], hprime := hprime_12825, heq := rfl },
  { C := 3380195, D := 1824768, P := 2336156365099, Q := 2163747505920, lo := 762725, hi := 1525448, k := 10353239438815, N0 := 62357385104027181871356385549202442785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (43, 1), (53, 1), (2393, 1), (10253, 1), (128998576061229001874063, 1)], hprime := hprime_12826, heq := rfl },
  { C := 3380195, D := 1824768, P := 2335936409693, Q := 2163543782400, lo := 762960, hi := 1525917, k := 10349082736265, N0 := 62345643400588370287234455025059727735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (5939, 1), (103424975273, 1), (62821064496462061, 1)], hprime := hprime_12827, heq := rfl },
  { C := 3380195, D := 1824768, P := 2335736450233, Q := 2163358579200, lo := 763173, hi := 1526344, k := 10345303915765, N0 := 62334970084111553435858488957022356235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (83384013542784310977451444298519, 1)], hprime := hprime_12828, heq := rfl },
  { C := 3380195, D := 1824768, P := 2335696458341, Q := 2163321538560, lo := 763216, hi := 1526429, k := 10344548151665, N0 := 62332835530459235577023126169316347535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (479, 1), (1657, 1), (116682026093, 1), (3987214441657753, 1)], hprime := hprime_12829, heq := rfl },
  { C := 3380195, D := 1824768, P := 1792506585251, Q := 1660217045760, lo := 76327150, hi := 152654297, k := 79382263415, N0 := 36711745616682053393414201105574971785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (942699302512771, 1), (124222776253609333, 1)], hprime := hprime_12830, heq := rfl },
  { C := 3380195, D := 1824768, P := 2335616474557, Q := 2163247457280, lo := 763301, hi := 1526600, k := 10343036623465, N0 := 62328566532797645370792231019805795735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (971, 1), (9609501825793398982529581867, 1)], hprime := hprime_12831, heq := rfl },
  { C := 3380195, D := 1824768, P := 2335516494827, Q := 2163154855680, lo := 763408, hi := 1526813, k := 10341147213215, N0 := 62323230491301367946953294131482853985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (18557821, 1), (1910133551, 1), (2514050390179021, 1)], hprime := hprime_12832, heq := rfl },
  { C := 3380195, D := 1824768, P := 2335436511043, Q := 2163080774400, lo := 763494, hi := 1526984, k := 10339635685015, N0 := 62318961822568914275041890259676698985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2584240589781004116734061383357939, 1)], hprime := hprime_12833, heq := rfl },
  { C := 3380195, D := 1824768, P := 2335096579961, Q := 2162765928960, lo := 763857, hi := 1527711, k := 10333211690165, N0 := 62300821611396288152085901389784841035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2583488352120932537926017059497609, 1)], hprime := hprime_12834, heq := rfl },
  { C := 3380195, D := 1824768, P := 2335036592123, Q := 2162710368000, lo := 763921, hi := 1527840, k := 10332078044015, N0 := 62297620671767556144281479418675235985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1611947681, 1), (1602629940236411539391819, 1)], hprime := hprime_12835, heq := rfl },
  { C := 3380195, D := 1824768, P := 2335016596177, Q := 2162691847680, lo := 763943, hi := 1527882, k := 10331700161965, N0 := 62296553710165153060253310499288945235, pe := [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (1549, 1), (5171, 1), (456611, 1), (133927093, 1), (21352023311, 1)], hprime := hprime_12836, heq := rfl },
  { C := 3380195, D := 1824768, P := 2334616677257, Q := 2162321441280, lo := 764371, hi := 1528739, k := 10324142520965, N0 := 62275216396870387829886964564838778235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (133588099, 1), (3574289749, 1), (23617556956891, 1)], hprime := hprime_12837, heq := rfl },
  { C := 3380195, D := 1824768, P := 2334416717797, Q := 2162136238080, lo := 764585, hi := 1529168, k := 10320363700465, N0 := 62264549110761074107701671921382014735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (191, 1), (427466710849, 1), (241405198899414041, 1)], hprime := hprime_12838, heq := rfl },
  { C := 3380195, D := 1824768, P := 1831138752923, Q := 1695998304000, lo := 7646679, hi := 15293355, k := 809450384015, N0 := 38311228150244749535672116467385455985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1048681, 1), (1514939916151441841575180819, 1)], hprime := hprime_12839, heq := rfl },
  { C := 3380195, D := 1824768, P := 2334296742121, Q := 2162025116160, lo := 764714, hi := 1529425, k := 10318096408165, N0 := 62258149177667667920149818038913819035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (207293, 1), (1779206115491527258128042859, 1)], hprime := hprime_12840, heq := rfl },
  { C := 3380195, D := 1824768, P := 2333896823201, Q := 2161654709760, lo := 765144, hi := 1530284, k := 10310538767165, N0 := 62236818442955633376173297658551588035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1831, 1), (5171839, 1), (54288071, 1), (5020215563017631, 1)], hprime := hprime_12841, heq := rfl },
  { C := 3380195, D := 1824768, P := 2333756851579, Q := 2161525067520, lo := 765294, hi := 1530585, k := 10307893592815, N0 := 62229353549245404688370180129398848785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1552924165229071, 1), (1661719725102731429, 1)], hprime := hprime_12842, heq := rfl },
  { C := 3380195, D := 1824768, P := 2333716859687, Q := 2161488026880, lo := 765337, hi := 1530671, k := 10307137828715, N0 := 62227220804703337768292019369067022485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (167, 1), (1301, 1), (3499769411, 1), (261045726372947819, 1)], hprime := hprime_12843, heq := rfl },
  { C := 3380195, D := 1824768, P := 2333696863741, Q := 2161469506560, lo := 765358, hi := 1530714, k := 10306759946665, N0 := 62226154446137684997182917792138792535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2580392056650951067683305734693709, 1)], hprime := hprime_12844, heq := rfl },
  { C := 3380195, D := 1824768, P := 2333596884011, Q := 2161376904960, lo := 765466, hi := 1530929, k := 10304870536415, N0 := 62220822790363228030937197939874474785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (701, 1), (230471, 1), (2281477233404965598943847, 1)], hprime := hprime_12845, heq := rfl },
  { C := 3380195, D := 1824768, P := 2333236956983, Q := 2161043539200, lo := 765853, hi := 1531704, k := 10298068659515, N0 := 62201630720917718024789681318523212485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2072570881, 1), (1244529261360122168078119, 1)], hprime := hprime_12846, heq := rfl },
  { C := 3380195, D := 1824768, P := 2333096985361, Q := 2160913896960, lo := 766004, hi := 1532006, k := 10295423485165, N0 := 62194167937836115432203299487973686035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (79333510427, 1), (32509158202264738926067, 1)], hprime := hprime_12847, heq := rfl },
  { C := 3380195, D := 1824768, P := 2333056993469, Q := 2160876856320, lo := 766047, hi := 1532092, k := 10294667721065, N0 := 62192035796330798825044206070099920535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (945930253747, 1), (30633624501836577623, 1)], hprime := hprime_12848, heq := rfl },
  { C := 3380195, D := 1824768, P := 2332997005631, Q := 2160821295360, lo := 766112, hi := 1532221, k := 10293534074915, N0 := 62188837652599727358955459959477688285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (36647833, 1), (70368269936326911642201223, 1)], hprime := hprime_12849, heq := rfl },
  { C := 3380195, D := 1824768, P := 2332937017793, Q := 2160765734400, lo := 766177, hi := 1532350, k := 10292400428765, N0 := 62185639591100940026446586668281555235, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (61, 1), (263, 1), (8273, 1), (51536257947489460463963, 1)], hprime := hprime_12850, heq := rfl },
  { C := 3380195, D := 1824768, P := 2332817042117, Q := 2160654612480, lo := 766306, hi := 1532609, k := 10290133136465, N0 := 62179243714800217762168458544167586735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3391, 1), (760379464476257422055643975979, 1)], hprime := hprime_12851, heq := rfl },
  { C := 3380195, D := 1824768, P := 2332797046171, Q := 2160636092160, lo := 766328, hi := 1532652, k := 10289755254415, N0 := 62178177767395985658958721064369852785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (72707, 1), (2116764023597, 1), (112438691914729, 1)], hprime := hprime_12852, heq := rfl },
  { C := 3380195, D := 1824768, P := 2332757054279, Q := 2160599051520, lo := 766371, hi := 1532739, k := 10288999490315, N0 := 62176045899998282830399203711249751285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (151, 1), (26177, 1), (93183919324684665921767831, 1)], hprime := hprime_12853, heq := rfl },
  { C := 3380195, D := 1824768, P := 2332497106981, Q := 2160358287360, lo := 766651, hi := 1533300, k := 10284087023665, N0 := 62162189652762959225210963126418499535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (344459563541, 1), (7483431553693845822049, 1)], hprime := hprime_12854, heq := rfl },
  { C := 3380195, D := 1824768, P := 2332457115089, Q := 2160321246720, lo := 766695, hi := 1533386, k := 10283331259565, N0 := 62160058059472870175251021838052062035, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (48634927810118082126329437043453, 1)], hprime := hprime_12855, heq := rfl },
  { C := 3380195, D := 1824768, P := 2332317143467, Q := 2160191604480, lo := 766846, hi := 1533689, k := 10280686085215, N0 := 62152597770770552967920782196760877985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12512947, 1), (7261924783, 1), (28363555309958039, 1)], hprime := hprime_12856, heq := rfl },
  { C := 3380195, D := 1824768, P := 2332197167791, Q := 2160080482560, lo := 766976, hi := 1533948, k := 10278418792915, N0 := 62146203593937036130960025674119626285, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (933847, 1), (17140588675910567160889177, 1)], hprime := hprime_12857, heq := rfl },
  { C := 3380195, D := 1824768, P := 2332037200223, Q := 2159932320000, lo := 767149, hi := 1534294, k := 10275395736515, N0 := 62137678536493226068398225631471463485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (510635633, 1), (2014773611, 1), (86363928377057, 1)], hprime := hprime_12858, heq := rfl },
  { C := 3380195, D := 1824768, P := 2331917224547, Q := 2159821198080, lo := 767278, hi := 1534554, k := 10273128444215, N0 := 62131285127161027811516282090140470985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (5493513899696242976773631509831, 1)], hprime := hprime_12859, heq := rfl },
  { C := 3380195, D := 1824768, P := 2331837240763, Q := 2159747116800, lo := 767365, hi := 1534727, k := 10271616916015, N0 := 62127023037011304825994703772422251985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (770776133, 1), (3342450769357354004956783, 1)], hprime := hprime_12860, heq := rfl },
  { C := 3380195, D := 1824768, P := 2331737261033, Q := 2159654515200, lo := 767473, hi := 1534944, k := 10269727505765, N0 := 62121695629904861428042412923839726235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (736077997033, 1), (152161353670047070871, 1)], hprime := hprime_12861, heq := rfl },
  { C := 3380195, D := 1824768, P := 2331537301573, Q := 2159469312000, lo := 767690, hi := 1535377, k := 10265948685265, N0 := 62111041500961009078636771388558834735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (8281731694387892031101877377299, 1)], hprime := hprime_12862, heq := rfl },
  { C := 3380195, D := 1824768, P := 2331357338059, Q := 2159302629120, lo := 767885, hi := 1535767, k := 10262547746815, N0 := 62101453566118241233180485791353974785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (42859, 1), (8583697922418695498546571143, 1)], hprime := hprime_12863, heq := rfl },
  { C := 3380195, D := 1824768, P := 2331257358329, Q := 2159210027520, lo := 767994, hi := 1535984, k := 10260658336565, N0 := 62096127255442252949626499201786105035, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (11311, 1), (8693278301, 1), (90613899625005971, 1)], hprime := hprime_12864, heq := rfl },
  { C := 3380195, D := 1824768, P := 2331137382653, Q := 2159098905600, lo := 768124, hi := 1536245, k := 10258391044265, N0 := 62089735984149442165821248965533691735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7177, 1), (358748092588541096726421285157, 1)], hprime := hprime_12865, heq := rfl },
  { C := 3380195, D := 1824768, P := 2331117386707, Q := 2159080385280, lo := 768146, hi := 1536288, k := 10258013162215, N0 := 62088670804246528642690324467046216985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (61, 1), (3246772874733878342122763715323, 1)], hprime := hprime_12866, heq := rfl },
  { C := 3380195, D := 1824768, P := 2330957419139, Q := 2158932222720, lo := 768319, hi := 1536635, k := 10254990105815, N0 := 62080149693952356991962419756850815785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (7170856647777260075411912598101, 1)], hprime := hprime_12867, heq := rfl },
  { C := 3380195, D := 1824768, P := 2330937423193, Q := 2158913702400, lo := 768341, hi := 1536679, k := 10254612223765, N0 := 62079084596281727602411368077789440235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (353, 1), (2557, 1), (74551, 1), (5190321467, 1), (1052947782311, 1)], hprime := hprime_12868, heq := rfl },
  { C := 3380195, D := 1824768, P := 2330697471841, Q := 2158691458560, lo := 768602, hi := 1537200, k := 10250077639165, N0 := 62066304136913970752157645697412460035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2573763389463569179023746452308209, 1)], hprime := hprime_12869, heq := rfl },
  { C := 3380195, D := 1824768, P := 2330657479949, Q := 2158654417920, lo := 768645, hi := 1537287, k := 10249321875065, N0 := 62064174188269564373795160797568006535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (3253697932775738480977299869099, 1)], hprime := hprime_12870, heq := rfl },
  { C := 3380195, D := 1824768, P := 134412164771, Q := 124492515840, lo := 768777, hi := 1537552, k := 590990539895, N0 := 206424492839943771568289221640192905, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (599, 1), (13029125212507, 1), (619936769908549, 1)], hprime := hprime_12871, heq := rfl },
  { C := 3380195, D := 1824768, P := 2330357540759, Q := 2158376613120, lo := 768972, hi := 1537940, k := 10243653644315, N0 := 62048200738393875095124722323937677285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (111870116449970476782671298441233, 1)], hprime := hprime_12872, heq := rfl },
  { C := 3380195, D := 1824768, P := 2330237565083, Q := 2158265491200, lo := 769102, hi := 1538201, k := 10241386352015, N0 := 62041811934069588318715656670468239985, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (21664371217, 1), (997939370366124173693, 1)], hprime := hprime_12873, heq := rfl },
  { C := 3380195, D := 1824768, P := 2330217569137, Q := 2158246970880, lo := 769124, hi := 1538245, k := 10241008469965, N0 := 62040747165328095463484096269111261235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1840235587, 1), (1398029476230794420605547, 1)], hprime := hprime_12874, heq := rfl },
  { C := 3380195, D := 1824768, P := 191917502003, Q := 177753945600, lo := 769605, hi := 1539206, k := 842926211015, N0 := 420836343745300893037610258528124985, pe := [(5, 1), (7, 2), (419, 1), (4099521150896701505407532594887, 1)], hprime := hprime_12875, heq := rfl },
  { C := 3380195, D := 1824768, P := 2329737666433, Q := 2157802483200, lo := 769647, hi := 1539291, k := 10231939300765, N0 := 62015195456608404723922407284080411235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (17030755075804926098845462425239, 1)], hprime := hprime_12876, heq := rfl },
  { C := 3380195, D := 1824768, P := 2329397735351, Q := 2157487637760, lo := 770018, hi := 1540034, k := 10225515305915, N0 := 61997099513815403844797952871905289285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (587, 1), (1367, 1), (10753, 1), (42564722263823526962101, 1)], hprime := hprime_12877, heq := rfl },
  { C := 3380195, D := 1824768, P := 2329157783999, Q := 2157265393920, lo := 770281, hi := 1540558, k := 10220980721315, N0 := 61984327496962151375411173285941160285, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (3037, 1), (27653, 1), (160711, 1), (18141407, 1), (256039608767, 1)], hprime := hprime_12878, heq := rfl },
  { C := 3380195, D := 1824768, P := 1830818817787, Q := 1695701978880, lo := 7702879, hi := 15405755, k := 803404271215, N0 := 38297841867365939683922028305463619985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (290711, 1), (780418454010229733301730507, 1)], hprime := hprime_12879, heq := rfl },
  { C := 3380195, D := 1824768, P := 2329137788053, Q := 2157246873600, lo := 770302, hi := 1540602, k := 10220602839265, N0 := 61983263221614363321658849801140776735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (3257, 1), (49279, 1), (552216689072081403760847, 1)], hprime := hprime_12880, heq := rfl },
  { C := 3380195, D := 1824768, P := 2328897836701, Q := 2157024629760, lo := 770565, hi := 1541127, k := 10216068254665, N0 := 61970492630120702500989865751895700535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5801, 1), (55691, 1), (553171, 1), (14379718902089939669, 1)], hprime := hprime_12881, heq := rfl },
  { C := 3380195, D := 1824768, P := 2328717873187, Q := 2156857946880, lo := 770762, hi := 1541521, k := 10212667316215, N0 := 61960915549939440288076792318935934985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (719, 1), (57050387, 1), (1435915531, 1), (43622864688173, 1)], hprime := hprime_12882, heq := rfl },
  { C := 3380195, D := 1824768, P := 2328597897511, Q := 2156746824960, lo := 770893, hi := 1541784, k := 10210400023915, N0 := 61954531240980019480700774127426587285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2569128394815675698971626544782359, 1)], hprime := hprime_12883, heq := rfl },
  { C := 3380195, D := 1824768, P := 2328537909673, Q := 2156691264000, lo := 770959, hi := 1541915, k := 10209266377765, N0 := 61951339209848735277382574260811062235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (571, 1), (264653963920600038850885685227, 1)], hprime := hprime_12884, heq := rfl },
  { C := 3380195, D := 1824768, P := 2328437929943, Q := 2156598662400, lo := 771069, hi := 1542135, k := 10207376967515, N0 := 61946019340701670790918625192954296485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (30949101489450235088853173519933, 1)], hprime := hprime_12885, heq := rfl },
  { C := 3380195, D := 1824768, P := 2328297958321, Q := 2156469020160, lo := 771222, hi := 1542442, k := 10204731793165, N0 := 61938571907646439799908502988609954035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (2857026244408982994670213338091, 1)], hprime := hprime_12886, heq := rfl },
  { C := 3380195, D := 1824768, P := 2328237970483, Q := 2156413459200, lo := 771288, hi := 1542573, k := 10203598147015, N0 := 61935380287676576264489667219124924985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (29063, 1), (4833397, 1), (18283470365943476728849, 1)], hprime := hprime_12887, heq := rfl },
  { C := 3380195, D := 1824768, P := 2328137990753, Q := 2156320857600, lo := 771398, hi := 1542793, k := 10201708736765, N0 := 61930061103798546224524658313152319235, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (241, 1), (10942471681, 1), (19874018434028901841, 1)], hprime := hprime_12888, heq := rfl },
  { C := 3380195, D := 1824768, P := 2328058006969, Q := 2156246776320, lo := 771486, hi := 1542968, k := 10200197208565, N0 := 61925805921160690459712396827226433035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (61, 1), (1693, 1), (315278407, 1), (3429063633397834753, 1)], hprime := hprime_12889, heq := rfl },
  { C := 3380195, D := 1824768, P := 2327998019131, Q := 2156191215360, lo := 771551, hi := 1543100, k := 10199063562415, N0 := 61922614630119963458613052335445800785, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (83, 1), (4003, 1), (11491, 1), (7390930527659845325011, 1)], hprime := hprime_12890, heq := rfl },
  { C := 3380195, D := 1824768, P := 2327758067779, Q := 2155968971520, lo := 771815, hi := 1543627, k := 10194528977815, N0 := 61909850288279896790014402562584263785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1297, 1), (50549, 1), (39157949593012686127734103, 1)], hprime := hprime_12891, heq := rfl },
  { C := 3380195, D := 1824768, P := 2327718075887, Q := 2155931930880, lo := 771859, hi := 1543715, k := 10193773213715, N0 := 61907723025890105441927763097325717485, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (89, 1), (1871, 1), (75944745764273682948155627, 1)], hprime := hprime_12892, heq := rfl },
  { C := 3380195, D := 1824768, P := 2327638092103, Q := 2155857849600, lo := 771947, hi := 1543891, k := 10192261685515, N0 := 61903468610753568257194314592710090485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3594691088629, 1), (714111690854863511291, 1)], hprime := hprime_12893, heq := rfl },
  { C := 3380195, D := 1824768, P := 2327538112373, Q := 2155765248000, lo := 772057, hi := 1544111, k := 10190372275265, N0 := 61898150797413607110227186010505804735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1562045503, 1), (1643223841795477586967163, 1)], hprime := hprime_12894, heq := rfl },
  { C := 3380195, D := 1824768, P := 2327298161021, Q := 2155543004160, lo := 772321, hi := 1544639, k := 10185837690665, N0 := 61885388977363587204744636033377976535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (174238116746051, 1), (2104067413774093337, 1)], hprime := hprime_12895, heq := rfl },
  { C := 3380195, D := 1824768, P := 2327058209669, Q := 2155320760320, lo := 772585, hi := 1545168, k := 10181303106065, N0 := 61872628473030113436540051167067735535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (6781, 1), (703728767141, 1), (17344051606653659, 1)], hprime := hprime_12896, heq := rfl },
  { C := 3380195, D := 1824768, P := 2327038213723, Q := 2155302240000, lo := 772607, hi := 1545212, k := 10180925224015, N0 := 61871565157058973607886243908905175985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (167, 1), (1567, 1), (356441, 1), (1447695132524218855769, 1)], hprime := hprime_12897, heq := rfl },
  { C := 3380195, D := 1824768, P := 2326938233993, Q := 2155209638400, lo := 772718, hi := 1545432, k := 10179035813765, N0 := 61866248714257081353916995650469210235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (98947, 1), (248707, 1), (104249955142133361089041, 1)], hprime := hprime_12898, heq := rfl },
  { C := 3380195, D := 1824768, P := 2326638294803, Q := 2154931833600, lo := 773048, hi := 1546094, k := 10173367583015, N0 := 61850300756389473485007131198929632985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1069, 1), (20161, 1), (204761872361, 1), (581186720508311, 1)], hprime := hprime_12899, heq := rfl },
  { C := 3380195, D := 1824768, P := 2326618298857, Q := 2154913313280, lo := 773071, hi := 1546138, k := 10172989700965, N0 := 61849237632293663301373027186094638235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (383, 1), (9353706491, 1), (2722129762589968051, 1)], hprime := hprime_12900, heq := rfl },
  { C := 3380195, D := 1824768, P := 2326518319127, Q := 2154820711680, lo := 773181, hi := 1546359, k := 10171100290715, N0 := 61843922148868419272502295154296496485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (382313810458873, 1), (6707949309147417343, 1)], hprime := hprime_12901, heq := rfl },
  { C := 3380195, D := 1824768, P := 2326338355613, Q := 2154654028800, lo := 773380, hi := 1546756, k := 10167699352265, N0 := 61834354854328968955594087233042535735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (7986611, 1), (3868137855140212040781253, 1)], hprime := hprime_12902, heq := rfl },
  { C := 3380195, D := 1824768, P := 2326218379937, Q := 2154542906880, lo := 773512, hi := 1547022, k := 10165432059965, N0 := 61827977069130756078887979382670391235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (9721, 1), (11467242369593147073206607983, 1)], hprime := hprime_12903, heq := rfl },
  { C := 3380195, D := 1824768, P := 2326158392099, Q := 2154487345920, lo := 773579, hi := 1547154, k := 10164298413815, N0 := 61824788299880075840904734686623467785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (761060847430619, 1), (198155928360604633, 1)], hprime := hprime_12904, heq := rfl },
  { C := 3380195, D := 1824768, P := 2325958432639, Q := 2154302142720, lo := 773800, hi := 1547597, k := 10160519593315, N0 := 61814159662944304901259667173433328285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7276021, 1), (352295227156552767391668179, 1)], hprime := hprime_12905, heq := rfl },
  { C := 3380195, D := 1824768, P := 2325858452909, Q := 2154209541120, lo := 773910, hi := 1547818, k := 10158630183065, N0 := 61808845687110936654686603497780338535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3083, 1), (8527, 1), (9931, 1), (9817492928679279130379, 1)], hprime := hprime_12906, heq := rfl },
  { C := 3380195, D := 1824768, P := 2325738477233, Q := 2154098419200, lo := 774043, hi := 1548084, k := 10156362890765, N0 := 61802469217629269915258460758225781235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (457799, 1), (6774763, 1), (3843144917, 1), (215012076241, 1)], hprime := hprime_12907, heq := rfl },
  { C := 3380195, D := 1824768, P := 2325598505611, Q := 2153968776960, lo := 774198, hi := 1548394, k := 10153717716415, N0 := 61795030418963872950134984593621854785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (742001503207, 1), (3453516211323706042637, 1)], hprime := hprime_12908, heq := rfl },
  { C := 3380195, D := 1824768, P := 1792446597413, Q := 1660161484800, lo := 77430367, hi := 154860731, k := 78248617265, N0 := 36709288468063309615559430843532630735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (953, 1), (815466919, 1), (1958797098653537916827, 1)], hprime := hprime_12909, heq := rfl },
  { C := 3380195, D := 1824768, P := 2325498525881, Q := 2153876175360, lo := 774309, hi := 1548615, k := 10151828306165, N0 := 61789717265453346039360649112229857035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2562293894482825877642987730136009, 1)], hprime := hprime_12910, heq := rfl },
  { C := 3380195, D := 1824768, P := 2325438538043, Q := 2153820614400, lo := 774376, hi := 1548748, k := 10150694660015, N0 := 61786529482990075404335878249296123985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (635463419822603, 1), (4031957818033479713, 1)], hprime := hprime_12911, heq := rfl },
  { C := 3380195, D := 1824768, P := 2325238578583, Q := 2153635411200, lo := 774597, hi := 1549192, k := 10146915839515, N0 := 61775904135345669807885723513149952485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2561721092073218735554042028328839, 1)], hprime := hprime_12912, heq := rfl },
  { C := 3380195, D := 1824768, P := 2325198586691, Q := 2153598370560, lo := 774642, hi := 1549281, k := 10146160075415, N0 := 61773779175459834200035522991822183785, pe := [(5, 1), (7, 3), (13, 1), (31, 2), (53, 1), (1321, 1), (47051, 1), (538844927, 1), (1624283987743, 1)], hprime := hprime_12913, heq := rfl },
  { C := 3380195, D := 1824768, P := 2325018623177, Q := 2153431687680, lo := 774842, hi := 1549680, k := 10142759136965, N0 := 61764217308251136699398921152690770235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (92993, 1), (25930586443, 1), (17412344207446151, 1)], hprime := hprime_12914, heq := rfl },
  { C := 3380195, D := 1824768, P := 2324758675879, Q := 2153190923520, lo := 775130, hi := 1550258, k := 10137846670315, N0 := 61750407028862643765359586627048971285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (134771777838346178433077439521261, 1)], hprime := hprime_12915, heq := rfl },
  { C := 3380195, D := 1824768, P := 2324658696149, Q := 2153098321920, lo := 775242, hi := 1550480, k := 10135957260065, N0 := 61745095794105413304782283598932621535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (361817683, 1), (7076612485040611907805223, 1)], hprime := hprime_12916, heq := rfl },
  { C := 3380195, D := 1824768, P := 1830538874543, Q := 1695442694400, lo := 7752752, hi := 15505502, k := 798113922515, N0 := 38286130788600277513837733617057661485, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (31, 1), (53, 1), (83, 1), (227, 1), (22842393436862454348268511, 1)], hprime := hprime_12917, heq := rfl },
  { C := 3380195, D := 1824768, P := 2324518724527, Q := 2152968679680, lo := 775397, hi := 1550791, k := 10133312085715, N0 := 61737660449195949950013465850224861485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (367, 1), (474319, 1), (130710444061, 1), (112516451096363, 1)], hprime := hprime_12918, heq := rfl },
  { C := 3380195, D := 1824768, P := 2324398748851, Q := 2152857557760, lo := 775531, hi := 1551058, k := 10131044793415, N0 := 61731287652756307843819642378369401785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (39706007953043, 1), (1056895404399681733, 1)], hprime := hprime_12919, heq := rfl },
  { C := 3380195, D := 1824768, P := 1830518878597, Q := 1695424174080, lo := 7756340, hi := 15512677, k := 797736040465, N0 := 38285294351501062232053035155502794735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (53932182653, 1), (29437215521942931331513, 1)], hprime := hprime_12920, heq := rfl },
  { C := 3380195, D := 1824768, P := 2324118805607, Q := 2152598273280, lo := 775842, hi := 1551682, k := 10125754444715, N0 := 61716419073566007229498742579557094485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (43, 1), (53, 1), (396541, 1), (10317781, 1), (847411399, 1), (1009781411, 1)], hprime := hprime_12921, heq := rfl },
  { C := 3380195, D := 1824768, P := 2324098809661, Q := 2152579752960, lo := 775865, hi := 1551726, k := 10125376562665, N0 := 61715357100722174915982858038687488535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (26249, 1), (7499803156458053479514252857, 1)], hprime := hprime_12922, heq := rfl },
  { C := 3380195, D := 1824768, P := 61126476839, Q := 56615328000, lo := 775865, hi := 1551727, k := 266309004395, N0 := 42691636183133009613167468638835605, pe := [(5, 1), (7, 1), (23, 1), (53033088426252185854866420669361, 1)], hprime := hprime_12923, heq := rfl },
  { C := 3380195, D := 1824768, P := 2324038821823, Q := 2152524192000, lo := 775932, hi := 1551860, k := 10124242916515, N0 := 61712171237012200731155119629029403485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (193603, 1), (9438136553, 1), (1400506797716547421, 1)], hprime := hprime_12924, heq := rfl },
  { C := 3380195, D := 1824768, P := 17274612697, Q := 15999742080, lo := 776007, hi := 1552011, k := 75246338965, N0 := 3409578610544936511240836220976235, pe := [(5, 1), (7, 1), (23, 1), (4235501379558927343156318286927, 1)], hprime := hprime_12925, heq := rfl },
  { C := 3380195, D := 1824768, P := 2323918846147, Q := 2152413070080, lo := 776065, hi := 1552128, k := 10121975624215, N0 := 61705799756289104762239261267991530985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (3836302857670632116799112030217, 1)], hprime := hprime_12926, heq := rfl },
  { C := 3380195, D := 1824768, P := 2323858858309, Q := 2152357509120, lo := 776132, hi := 1552261, k := 10120841978065, N0 := 61702614139275982978151141316611743535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (32099, 1), (1919839, 1), (278659412310093052181, 1)], hprime := hprime_12927, heq := rfl },
  { C := 3380195, D := 1824768, P := 2323698890741, Q := 2152209346560, lo := 776311, hi := 1552618, k := 10117818921665, N0 := 61694119562598825095862199674571017535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (167, 1), (991, 1), (102373943201928883207699547, 1)], hprime := hprime_12928, heq := rfl },
  { C := 3380195, D := 1824768, P := 2323638902903, Q := 2152153785600, lo := 776378, hi := 1552752, k := 10116685275515, N0 := 61690934247104078468233613394420260485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (134564119, 1), (1594610717027, 1), (11922027795803, 1)], hprime := hprime_12929, heq := rfl },
  { C := 3380195, D := 1824768, P := 2323618906957, Q := 2152135265280, lo := 776400, hi := 1552797, k := 10116307393465, N0 := 61689872493546337177597389705353585735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (149, 1), (903621877384839601330364265619, 1)], hprime := hprime_12930, heq := rfl },
  { C := 3380195, D := 1824768, P := 2323438943443, Q := 2151968582400, lo := 776601, hi := 1553199, k := 10112906455015, N0 := 61680317122688086229770740600884008985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (1483, 1), (8714825948249, 1), (375533640653471, 1)], hprime := hprime_12931, heq := rfl },
  { C := 3380195, D := 1824768, P := 2323338963713, Q := 2151875980800, lo := 776713, hi := 1553422, k := 10111017044765, N0 := 61675008903114607333788774285057963235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (2844868934386958270900617074011, 1)], hprime := hprime_12932, heq := rfl },
  { C := 3380195, D := 1824768, P := 2323198992091, Q := 2151746338560, lo := 776869, hi := 1553735, k := 10108371870415, N0 := 61667577779462396169453427933556628785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (281, 1), (14177, 1), (9580852674263939099103521, 1)], hprime := hprime_12933, heq := rfl },
  { C := 3380195, D := 1824768, P := 2323159000199, Q := 2151709297920, lo := 776914, hi := 1553824, k := 10107616106315, N0 := 61665454683508334256080344652553775285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1621, 1), (1577508314596003502548651495579, 1)], hprime := hprime_12934, heq := rfl },
  { C := 3380195, D := 1824768, P := 2323099012361, Q := 2151653736960, lo := 776981, hi := 1553959, k := 10106482460165, N0 := 61662270108104144830670613747237911035, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (56239, 1), (382074181915918003533946049, 1)], hprime := hprime_12935, heq := rfl },
  { C := 3380195, D := 1824768, P := 2322859061009, Q := 2151431493120, lo := 777249, hi := 1554496, k := 10101947875565, N0 := 61649532628810228464830418320235446035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (113, 1), (229, 1), (8087, 1), (642965325347722893662089, 1)], hprime := hprime_12936, heq := rfl },
  { C := 3380195, D := 1824768, P := 2322599113711, Q := 2151190728960, lo := 777540, hi := 1555078, k := 10097035408915, N0 := 61635735177658060369251243625065122285, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (62339233426880405748118763875399, 1)], hprime := hprime_12937, heq := rfl },
  { C := 3380195, D := 1824768, P := 2322559121819, Q := 2151153688320, lo := 777585, hi := 1555167, k := 10096279644815, N0 := 61633612629919226013077312473569596785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11807, 1), (262733, 1), (823903163054064751096489, 1)], hprime := hprime_12938, heq := rfl },
  { C := 3380195, D := 1824768, P := 2322119211007, Q := 2150746241280, lo := 778079, hi := 1556154, k := 10087966239715, N0 := 61610267016939049346840339176951059485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (364978922525630457313707172044377, 1)], hprime := hprime_12939, heq := rfl },
  { C := 3380195, D := 1824768, P := 2321699296141, Q := 2150357314560, lo := 778550, hi := 1557098, k := 10080030716665, N0 := 61587986693504831715174120804721462535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (168677539, 1), (2162984687592796482847433, 1)], hprime := hprime_12940, heq := rfl },
  { C := 3380195, D := 1824768, P := 2321599316411, Q := 2150264712960, lo := 778663, hi := 1557323, k := 10078141306415, N0 := 61582682448491752608886007427823544785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2087, 1), (58237, 1), (724522528649318570356309, 1)], hprime := hprime_12941, heq := rfl },
  { C := 3380195, D := 1824768, P := 2321419352897, Q := 2150098030080, lo := 778865, hi := 1557728, k := 10074740367965, N0 := 61573135383094199152626513085389987235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2393315698394857, 1), (152407371560610511, 1)], hprime := hprime_12942, heq := rfl },
  { C := 3380195, D := 1824768, P := 2321399356951, Q := 2150079509760, lo := 778888, hi := 1557773, k := 10074362485915, N0 := 61572074643734628842808720835911869285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (150192276332120912887533316671127, 1)], hprime := hprime_12943, heq := rfl },
  { C := 3380195, D := 1824768, P := 2321239389383, Q := 2149931347200, lo := 779068, hi := 1558133, k := 10071339429515, N0 := 61563589057787202898585874117791322485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (43702639, 1), (4493509344888988109363677, 1)], hprime := hprime_12944, heq := rfl },
  { C := 3380195, D := 1824768, P := 2321059425869, Q := 2149764664320, lo := 779271, hi := 1558538, k := 10067938491065, N0 := 61554043472570763846764090525027550535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (150148293038432910555461186044877, 1)], hprime := hprime_12945, heq := rfl },
  { C := 3380195, D := 1824768, P := 2320819474517, Q := 2149542420480, lo := 779541, hi := 1559079, k := 10063403906465, N0 := 61541317176867489647786598539974576735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4744183, 1), (11907893051, 1), (45173439881348633, 1)], hprime := hprime_12946, heq := rfl },
  { C := 3380195, D := 1824768, P := 1830298923191, Q := 1695220450560, lo := 7796030, hi := 15592057, k := 793579337915, N0 := 38276094146446444445340419420857321285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (941, 1), (3833, 1), (592429, 1), (742806329384813035207, 1)], hprime := hprime_12947, heq := rfl },
  { C := 3380195, D := 1824768, P := 2320699498841, Q := 2149431298560, lo := 779677, hi := 1559350, k := 10061136614165, N0 := 61534954522409557349777089464004685035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (641, 1), (111101699, 1), (666872863, 1), (2336065452299, 1)], hprime := hprime_12948, heq := rfl },
  { C := 3380195, D := 1824768, P := 2320619515057, Q := 2149357217280, lo := 779767, hi := 1559531, k := 10059625085965, N0 := 61530712935509345003503800789860533235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (25362581, 1), (3170490721, 1), (31731072207253789, 1)], hprime := hprime_12949, heq := rfl },
  { C := 3380195, D := 1824768, P := 2320559527219, Q := 2149301656320, lo := 779835, hi := 1559666, k := 10058491439815, N0 := 61527531841271850566308685906916201785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (137117, 1), (160639, 1), (1166663, 1), (99287484612801911, 1)], hprime := hprime_12950, heq := rfl },
  { C := 3380195, D := 1824768, P := 2320439551543, Q := 2149190534400, lo := 779970, hi := 1559937, k := 10056224147515, N0 := 61521169899493714092658074599305836485, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (12567279711541007649646362942613, 1)], hprime := hprime_12951, heq := rfl },
  { C := 3380195, D := 1824768, P := 76525839121, Q := 70878213120, lo := 780005, hi := 1560008, k := 331629503725, N0 := 66911423239289464173756108382886675, pe := [(5, 2), (13, 1), (23, 1), (173, 1), (9749, 1), (32843, 1), (161599523854843617203, 1)], hprime := hprime_12952, heq := rfl },
  { C := 3380195, D := 1824768, P := 2320339571813, Q := 2149097932800, lo := 780083, hi := 1560163, k := 10054334737265, N0 := 61515868532610579661665509902321390735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (719, 1), (3347, 1), (2556149, 1), (13377268119487450667, 1)], hprime := hprime_12953, heq := rfl },
  { C := 3380195, D := 1824768, P := 2320319575867, Q := 2149079412480, lo := 780106, hi := 1560208, k := 10053956855215, N0 := 61514808286644714153326954569399867985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2447, 1), (1042457694441160932792441384037, 1)], hprime := hprime_12954, heq := rfl },
  { C := 3380195, D := 1824768, P := 2320259588029, Q := 2149023851520, lo := 780173, hi := 1560344, k := 10052823209065, N0 := 61511627603568640384031203783586032535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (136453, 1), (266711, 1), (70088366181012652850623, 1)], hprime := hprime_12955, heq := rfl },
  { C := 3380195, D := 1824768, P := 2320039632623, Q := 2148820128000, lo := 780422, hi := 1560841, k := 10048666506515, N0 := 61499965802499245261685696135136373485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (7682359, 1), (19527384987358519566994313, 1)], hprime := hprime_12956, heq := rfl },
  { C := 3380195, D := 1824768, P := 2320019636677, Q := 2148801607680, lo := 780445, hi := 1560886, k := 10048288624465, N0 := 61498905693587186642646928834591682735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (146520707, 1), (13013532229, 1), (191067967687309, 1)], hprime := hprime_12957, heq := rfl },
  { C := 3380195, D := 1824768, P := 2319659709649, Q := 2148468241920, lo := 780852, hi := 1561701, k := 10041486747565, N0 := 61479825295583530037966700993883134035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (254197, 1), (375773, 1), (426007, 1), (62651666914269127, 1)], hprime := hprime_12958, heq := rfl },
  { C := 3380195, D := 1824768, P := 2319599721811, Q := 2148412680960, lo := 780920, hi := 1561837, k := 10040353101415, N0 := 61476645517062581738049551221756389785, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (859, 1), (309109, 1), (47295742075223537680063, 1)], hprime := hprime_12959, heq := rfl },
  { C := 3380195, D := 1824768, P := 2319559729919, Q := 2148375640320, lo := 780966, hi := 1561928, k := 10039597337315, N0 := 61474525710399885167871380717797504285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4297, 1), (13291, 1), (306643, 1), (145563286911995236519, 1)], hprime := hprime_12960, heq := rfl },
  { C := 3380195, D := 1824768, P := 1830218939407, Q := 1695146369280, lo := 7810566, hi := 15621129, k := 792067809715, N0 := 38272748891443288119680862491194449485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1587093049614069588209863673696639, 1)], hprime := hprime_12961, heq := rfl },
  { C := 3380195, D := 1824768, P := 2319199802891, Q := 2148042274560, lo := 781374, hi := 1562744, k := 10032795460415, N0 := 61455449095081298707865302570689518785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1223, 1), (2083755088601964954579872458733, 1)], hprime := hprime_12962, heq := rfl },
  { C := 3380195, D := 1824768, P := 2319139815053, Q := 2147986713600, lo := 781442, hi := 1562881, k := 10031661814265, N0 := 61452269947007862098727177747496201735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (697967, 1), (58063997, 1), (107119037, 1), (3073327333, 1)], hprime := hprime_12963, heq := rfl },
  { C := 3380195, D := 1824768, P := 2318999843431, Q := 2147857071360, lo := 781601, hi := 1563198, k := 10029016639915, N0 := 61444852254628726085771058568924403285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (277, 1), (431, 1), (495923, 1), (2242763, 1), (618987489847003, 1)], hprime := hprime_12964, heq := rfl },
  { C := 3380195, D := 1824768, P := 2318959851539, Q := 2147820030720, lo := 781646, hi := 1563289, k := 10028260875815, N0 := 61442732996181257072792040194472845785, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (383, 1), (1793497118521, 1), (86261170314068591, 1)], hprime := hprime_12965, heq := rfl },
  { C := 3380195, D := 1824768, P := 2318759892079, Q := 2147634827520, lo := 781873, hi := 1563744, k := 10024482055315, N0 := 61432137252159139565096100451722386285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (157, 1), (733, 1), (1831, 1), (12541, 1), (402341, 1), (342288169128007, 1)], hprime := hprime_12966, heq := rfl },
  { C := 3380195, D := 1824768, P := 2318719900187, Q := 2147597786880, lo := 781919, hi := 1563835, k := 10023726291215, N0 := 61430018212997761574996742929073759985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2547377906406707923491467672779339, 1)], hprime := hprime_12967, heq := rfl },
  { C := 3380195, D := 1824768, P := 2318539936673, Q := 2147431104000, lo := 782124, hi := 1564244, k := 10020325352765, N0 := 61420482989049123354238934583998487235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (569, 1), (599, 1), (1283171, 1), (74072137159, 1), (78622610771, 1)], hprime := hprime_12968, heq := rfl },
  { C := 3380195, D := 1824768, P := 2318459952889, Q := 2147357022720, lo := 782215, hi := 1564426, k := 10018813824565, N0 := 61416245349298549419799541242307097035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (19809733, 1), (128563407379754071473395573, 1)], hprime := hprime_12969, heq := rfl },
  { C := 3380195, D := 1824768, P := 59628889519, Q := 55228262400, lo := 782327, hi := 1564651, k := 257638570195, N0 := 40625386714956314819308438208341805, pe := [(5, 1), (23, 1), (353264232303967954950508158333407, 1)], hprime := hprime_12970, heq := rfl },
  { C := 3380195, D := 1824768, P := 2318299985321, Q := 2147208860160, lo := 782397, hi := 1564790, k := 10015790768165, N0 := 61407770508369583596680076262530179035, pe := [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (61, 1), (197, 1), (6487971868181, 1), (90474010621597, 1)], hprime := hprime_12971, heq := rfl },
  { C := 3380195, D := 1824768, P := 134362605809, Q := 124446611520, lo := 782412, hi := 1564821, k := 580477701965, N0 := 206272295129752076238242633660051635, pe := [(5, 1), (7, 1), (23, 1), (184733, 1), (225399156803, 1), (6153869047682593, 1)], hprime := hprime_12972, heq := rfl },
  { C := 3380195, D := 1824768, P := 2318239997483, Q := 2147153299200, lo := 782465, hi := 1564927, k := 10014657122015, N0 := 61404592593780408991240043730728349985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (487, 1), (3641629, 1), (84763531, 1), (16938692656699603, 1)], hprime := hprime_12973, heq := rfl },
  { C := 3380195, D := 1824768, P := 2318120021807, Q := 2147042177280, lo := 782602, hi := 1565200, k := 10012389829715, N0 := 61398237011298912181099597125402989485, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (1153, 1), (5857306863229217531356197719, 1)], hprime := hprime_12974, heq := rfl },
  { C := 3380195, D := 1824768, P := 2317940058293, Q := 2146875494400, lo := 782807, hi := 1565611, k := 10008988891265, N0 := 61388704254318797967737973363110692735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (24239, 1), (1260401, 1), (14618999359, 1), (247817675843, 1)], hprime := hprime_12975, heq := rfl },
  { C := 3380195, D := 1824768, P := 2317920062347, Q := 2146856974080, lo := 782830, hi := 1565656, k := 10008611009215, N0 := 61387645104783387573797722289203825985, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (151, 1), (20753, 1), (163741, 1), (5160638449, 1), (7228086829, 1)], hprime := hprime_12976, heq := rfl },
  { C := 3380195, D := 1824768, P := 2317800086671, Q := 2146745852160, lo := 782966, hi := 1565930, k := 10006343716915, N0 := 61381290399446254855175919091090190285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (947, 1), (1621, 1), (87013, 1), (19055994191881499000989, 1)], hprime := hprime_12977, heq := rfl },
  { C := 3380195, D := 1824768, P := 2317760094779, Q := 2146708811520, lo := 783012, hi := 1566021, k := 10005587952815, N0 := 61379172237429240956595204975653288785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (347, 1), (96984241, 1), (2439728058981667994207, 1)], hprime := hprime_12978, heq := rfl },
  { C := 3380195, D := 1824768, P := 2317740098833, Q := 2146690291200, lo := 783035, hi := 1566067, k := 10005210070765, N0 := 61378113170126114696234826721172521235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (6265921, 1), (567796541303, 1), (1457025382133, 1)], hprime := hprime_12979, heq := rfl },
  { C := 3380195, D := 1824768, P := 1888076527, Q := 1748736000, lo := 783047, hi := 1566091, k := 8150313235, N0 := 40730829117347689381554791126765, pe := [(5, 1), (23, 1), (31, 1), (59, 1), (10043417, 1), (19281029095589954027, 1)], hprime := hprime_12980, heq := rfl },
  { C := 3380195, D := 1824768, P := 2317620123157, Q := 2146579169280, lo := 783172, hi := 1566341, k := 10002942778465, N0 := 61371758958182686779092260439615480735, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (2789, 1), (87959, 1), (3342341, 1), (58563345840295343, 1)], hprime := hprime_12981, heq := rfl },
  { C := 3380195, D := 1824768, P := 1830098963731, Q := 1695035247360, lo := 7832475, hi := 15664946, k := 789800517415, N0 := 38267731283046167409791103161453805785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (83, 1), (1223, 1), (822786768505190983021756829, 1)], hprime := hprime_12982, heq := rfl },
  { C := 3380195, D := 1824768, P := 2317520143427, Q := 2146486567680, lo := 783286, hi := 1566569, k := 10001053368215, N0 := 61366464032828476145189733264342138985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (3617, 1), (1398708904342552543558846789, 1)], hprime := hprime_12983, heq := rfl },
  { C := 3380195, D := 1824768, P := 2317320183967, Q := 2146301364480, lo := 783514, hi := 1567026, k := 9997274547715, N0 := 61355874867389089323883619075679615485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (379, 1), (15493, 1), (42943, 1), (27020111, 1), (21966745820057, 1)], hprime := hprime_12984, heq := rfl },
  { C := 3380195, D := 1824768, P := 24221137309, Q := 22433611200, lo := 783781, hi := 1567558, k := 104458207945, N0 := 6703060318533949456817156888608055, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (31, 2), (51270453019167652810119539, 1)], hprime := hprime_12985, heq := rfl },
  { C := 3380195, D := 1824768, P := 2316720305587, Q := 2145745754880, lo := 784201, hi := 1568399, k := 9985938086215, N0 := 61324112853223204431956797804765324985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2542986226548754071406045938410339, 1)], hprime := hprime_12986, heq := rfl },
  { C := 3380195, D := 1824768, P := 2316620325857, Q := 2145653153280, lo := 784315, hi := 1568628, k := 9984048675965, N0 := 61318819983676097137551091115144463235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (4049, 1), (5126267731027, 1), (3951807375092453, 1)], hprime := hprime_12987, heq := rfl },
  { C := 3380195, D := 1824768, P := 1830038975893, Q := 1694979686400, lo := 7843476, hi := 15686949, k := 788666871265, N0 := 38265222602196033255216032725722632735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2339, 1), (153247, 1), (186792957443, 1), (23699232216131, 1)], hprime := hprime_12988, heq := rfl },
  { C := 3380195, D := 1824768, P := 2316540342073, Q := 2145579072000, lo := 784407, hi := 1568811, k := 9982537147765, N0 := 61314585852502979569186271402299972235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (383, 1), (479, 1), (45821568641, 1), (302463026123065897, 1)], hprime := hprime_12989, heq := rfl },
  { C := 3380195, D := 1824768, P := 2316300390721, Q := 2145356828160, lo := 784682, hi := 1569362, k := 9978002563165, N0 := 61301884336127990955610455670978224035, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (229, 1), (811, 1), (61935257543580406423653091, 1)], hprime := hprime_12990, heq := rfl },
  { C := 3380195, D := 1824768, P := 2316140423153, Q := 2145208665600, lo := 784866, hi := 1569729, k := 9974979506765, N0 := 61293417389498301956158781356106829235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (26485113271, 1), (95967622342994892500359, 1)], hprime := hprime_12991, heq := rfl },
  { C := 3380195, D := 1824768, P := 2315960459639, Q := 2145041982720, lo := 785073, hi := 1570142, k := 9971578568315, N0 := 61283892773514316967204566716998353285, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (359, 1), (439, 1), (569, 1), (631, 1), (581377, 1), (5669659, 1), (114497693, 1)], hprime := hprime_12992, heq := rfl },
  { C := 3380195, D := 1824768, P := 1829998984001, Q := 1694942645760, lo := 7850828, hi := 15701653, k := 787911107165, N0 := 38263550193980546115265915112694128035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (35202432319, 1), (45073919437210882096111, 1)], hprime := hprime_12993, heq := rfl },
  { C := 3380195, D := 1824768, P := 2315840483963, Q := 2144930860800, lo := 785210, hi := 1570418, k := 9969311276015, N0 := 61277543440686414309134454388056531985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (1123, 1), (33772213124934706972755704179, 1)], hprime := hprime_12994, heq := rfl },
  { C := 3380195, D := 1824768, P := 2315660520449, Q := 2144764177920, lo := 785417, hi := 1570832, k := 9965910337565, N0 := 61268020058186691323878332040339544035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2540660172431544321952242672209809, 1)], hprime := hprime_12995, heq := rfl },
  { C := 3380195, D := 1824768, P := 2315640524503, Q := 2144745657600, lo := 785440, hi := 1570878, k := 9965532455515, N0 := 61266961950260213288616470012496600485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (53, 1), (5813767265098463957136781185547, 1)], hprime := hprime_12996, heq := rfl },
  { C := 3380195, D := 1824768, P := 2315600532611, Q := 2144708616960, lo := 785486, hi := 1570970, k := 9964776691415, N0 := 61264845761818018595952703563286079785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11417295622979, 1), (222515788739364496721, 1)], hprime := hprime_12997, heq := rfl },
  { C := 3380195, D := 1824768, P := 2315520548827, Q := 2144634535680, lo := 785578, hi := 1571154, k := 9963265163215, N0 := 61260613494576674722065001090766503985, pe := [(5, 1), (7, 1), (13, 3), (43, 1), (53, 1), (23143, 1), (25526749, 1), (591730223225082731, 1)], hprime := hprime_12998, heq := rfl },
  { C := 3380195, D := 1824768, P := 2315420569097, Q := 2144541934080, lo := 785693, hi := 1571384, k := 9961375752965, N0 := 61255323366105705213655055048682282235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (48761, 1), (218623, 1), (378809, 1), (7067695365062063, 1)], hprime := hprime_12999, heq := rfl },
  { C := 3380195, D := 1824768, P := 2315240605583, Q := 2144375251200, lo := 785901, hi := 1571798, k := 9957974814515, N0 := 61245801710483949033576261908913377485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (619, 1), (652081, 1), (3220499, 1), (1953771156775783199, 1)], hprime := hprime_13000, heq := rfl },
  { C := 3380195, D := 1824768, P := 2315160621799, Q := 2144301169920, lo := 785993, hi := 1571983, k := 9956463286315, N0 := 61241570101100878228327541991802595285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (83, 1), (797, 1), (240953, 1), (12453010189, 1), (190959448831, 1)], hprime := hprime_13001, heq := rfl },
  { C := 3380195, D := 1824768, P := 2315120629907, Q := 2144264129280, lo := 786039, hi := 1572075, k := 9955707522215, N0 := 61239454351230865581423097246197936985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1765304580601979, 1), (205506876310008863, 1)], hprime := hprime_13002, heq := rfl },
  { C := 3380195, D := 1824768, P := 2315040646123, Q := 2144190048000, lo := 786131, hi := 1572259, k := 9954195994015, N0 := 61235222961133885799054038180890085985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (6104572302209, 1), (3816210282832314919, 1)], hprime := hprime_13003, heq := rfl },
  { C := 3380195, D := 1824768, P := 2315000654231, Q := 2144153007360, lo := 786177, hi := 1572352, k := 9953440229915, N0 := 61233107320906918663589423861186893285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (499, 1), (691, 1), (863, 1), (24692333, 1), (26583010701337513, 1)], hprime := hprime_13004, heq := rfl },
  { C := 3380195, D := 1824768, P := 2314860682609, Q := 2144023365120, lo := 786339, hi := 1572674, k := 9950795055565, N0 := 61225702867925528156992828610217066035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (253281683, 1), (10024038590365560739463323, 1)], hprime := hprime_13005, heq := rfl },
  { C := 3380195, D := 1824768, P := 2314820690717, Q := 2143986324480, lo := 786385, hi := 1572767, k := 9950039291465, N0 := 61223587392163129288687959929366071735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (379, 1), (5916077, 1), (5866798474164759102131, 1)], hprime := hprime_13006, heq := rfl },
  { C := 3380195, D := 1824768, P := 191806411847, Q := 177651048960, lo := 786516, hi := 1573030, k := 824324112395, N0 := 420349276428748412211360615642710005, pe := [(5, 1), (7, 1), (15649, 1), (3564529, 1), (6110166739, 1), (35237124033197, 1)], hprime := hprime_13007, heq := rfl },
  { C := 3380195, D := 1824768, P := 2314560743419, Q := 2143745560320, lo := 786685, hi := 1573367, k := 9945126824815, N0 := 61209837690557281425154935714284016785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1619243, 1), (883849297, 1), (253364446672986247, 1)], hprime := hprime_13008, heq := rfl },
  { C := 3380195, D := 1824768, P := 2314460763689, Q := 2143652958720, lo := 786800, hi := 1573598, k := 9943237414565, N0 := 61204549754947222145541598190229107035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3329, 1), (25171, 1), (30288807590685147091053251, 1)], hprime := hprime_13009, heq := rfl },
  { C := 3380195, D := 1824768, P := 2314340788013, Q := 2143541836800, lo := 786939, hi := 1573875, k := 9940970122265, N0 := 61198204533733526166465126832592245735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (719, 1), (883, 1), (3997254688132518362318544257, 1)], hprime := hprime_13010, heq := rfl },
  { C := 3380195, D := 1824768, P := 2314320792067, Q := 2143523316480, lo := 786962, hi := 1573921, k := 9940592240215, N0 := 61197147028843798444122332147207362985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2585969, 1), (981342472419700601247058531, 1)], hprime := hprime_13011, heq := rfl },
  { C := 3380195, D := 1824768, P := 2314160824499, Q := 2143375153920, lo := 787147, hi := 1574291, k := 9937569183815, N0 := 61188687318655113199699465941832697785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (124567, 1), (107868379, 1), (188836834836415795663, 1)], hprime := hprime_13012, heq := rfl },
  { C := 3380195, D := 1824768, P := 2314140828553, Q := 2143356633600, lo := 787170, hi := 1574338, k := 9937191301765, N0 := 61187629895997669610936544075873914235, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (227011, 1), (1074229679, 1), (47948230259597893, 1)], hprime := hprime_13013, heq := rfl },
  { C := 3380195, D := 1824768, P := 2313960865039, Q := 2143189950720, lo := 787379, hi := 1574754, k := 9933790363315, N0 := 61178113503242097979969611379375358285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (347, 1), (562387925175850218368411681569, 1)], hprime := hprime_13014, heq := rfl },
  { C := 3380195, D := 1824768, P := 2313860885309, Q := 2143097349120, lo := 787494, hi := 1574986, k := 9931900953065, N0 := 61172826938170107593354154179088768535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (24671, 1), (14688805870209777704502488597, 1)], hprime := hprime_13015, heq := rfl },
  { C := 3380195, D := 1824768, P := 2313840889363, Q := 2143078828800, lo := 787518, hi := 1575032, k := 9931523071015, N0 := 61171769652566470893891020345506816985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (806371, 1), (3145783843769379144361947809, 1)], hprime := hprime_13016, heq := rfl },
  { C := 3380195, D := 1824768, P := 2313720913687, Q := 2142967706880, lo := 787656, hi := 1575310, k := 9929255778715, N0 := 61165426130819980342131920589342672485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (43037, 1), (1678219, 1), (2707037, 1), (1853258001535307, 1)], hprime := hprime_13017, heq := rfl },
  { C := 3380195, D := 1824768, P := 1829859012379, Q := 1694813003520, lo := 7876671, hi := 15753339, k := 785265932815, N0 := 38257697053039335592970058335085708785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (53239, 1), (1917363431, 1), (31524652563145207, 1)], hprime := hprime_13018, heq := rfl },
  { C := 3380195, D := 1824768, P := 2313620933957, Q := 2142875105280, lo := 787772, hi := 1575542, k := 9927366368465, N0 := 61160140113963217512715615518563410735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2536186610572806034116343168922389, 1)], hprime := hprime_13019, heq := rfl },
  { C := 3380195, D := 1824768, P := 2313320994767, Q := 2142597300480, lo := 788120, hi := 1576237, k := 9921698137715, N0 := 61144283433930997917464580629993945485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (363989, 1), (53175188569565158028118721, 1)], hprime := hprime_13020, heq := rfl },
  { C := 3380195, D := 1824768, P := 2313201019091, Q := 2142486178560, lo := 788259, hi := 1576516, k := 9919430845415, N0 := 61137941337544099014423276410548853785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (75824053, 1), (1477284271, 1), (22633539519403993, 1)], hprime := hprime_13021, heq := rfl },
  { C := 3380195, D := 1824768, P := 2313121035307, Q := 2142412097280, lo := 788352, hi := 1576702, k := 9917919317215, N0 := 61133713456024575598128790974087901985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2535090750820011428493833339170139, 1)], hprime := hprime_13022, heq := rfl },
  { C := 3380195, D := 1824768, P := 2313021055577, Q := 2142319495680, lo := 788468, hi := 1576934, k := 9916029906965, N0 := 61128428809705881661710366227076960235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (18561209, 1), (19509748278067181677444103, 1)], hprime := hprime_13023, heq := rfl },
  { C := 3380195, D := 1824768, P := 2313001059631, Q := 2142300975360, lo := 788492, hi := 1576980, k := 9915652024915, N0 := 61127371907852904252286638884150138285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (66746623, 1), (37976869327397505434254433, 1)], hprime := hprime_13024, heq := rfl },
  { C := 3380195, D := 1824768, P := 2312841092063, Q := 2142152812800, lo := 788678, hi := 1577352, k := 9912628968515, N0 := 61118917021958221511216311418439959485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2534477172795281837496011255170639, 1)], hprime := hprime_13025, heq := rfl },
  { C := 3380195, D := 1824768, P := 2312761108279, Q := 2142078731520, lo := 788771, hi := 1577538, k := 9911117440315, N0 := 61114689798296971163560808537387801285, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (6521, 1), (3093317, 1), (3619280663, 1), (846668880989, 1)], hprime := hprime_13026, heq := rfl },
  { C := 3380195, D := 1824768, P := 2312701120441, Q := 2142023170560, lo := 788840, hi := 1577678, k := 9909983794165, N0 := 61111519476488698225329032999262465035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (409702421, 1), (7508643371, 1), (823769689220399, 1)], hprime := hprime_13027, heq := rfl },
  { C := 3380195, D := 1824768, P := 2312521156927, Q := 2141856487680, lo := 789050, hi := 1578097, k := 9906582855715, N0 := 61102009004457584212112943301443051485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (25309, 1), (43037, 1), (2326222476431519360910583, 1)], hprime := hprime_13028, heq := rfl },
  { C := 3380195, D := 1824768, P := 2312461169089, Q := 2141800926720, lo := 789120, hi := 1578236, k := 9905449209565, N0 := 61098839011578447808200659041022112035, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (1051, 1), (1041764081, 1), (47225603478449960611, 1)], hprime := hprime_13029, heq := rfl },
  { C := 3380195, D := 1824768, P := 2312421177197, Q := 2141763886080, lo := 789166, hi := 1578329, k := 9904693445465, N0 := 61096725728676959168692398878200429735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (232207, 1), (25679881987, 1), (18472875481802327, 1)], hprime := hprime_13030, heq := rfl },
  { C := 3380195, D := 1824768, P := 2312301201521, Q := 2141652764160, lo := 789306, hi := 1578609, k := 9902426153165, N0 := 61090386099258584273047279241538314035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (25799, 1), (514102083477591491741977801, 1)], hprime := hprime_13031, heq := rfl },
  { C := 3380195, D := 1824768, P := 2312241213683, Q := 2141597203200, lo := 789376, hi := 1578749, k := 9901292507015, N0 := 61087216407897823025594528652346404985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8752689013, 1), (138369861499, 1), (2091606897397, 1)], hprime := hprime_13032, heq := rfl },
  { C := 3380195, D := 1824768, P := 2312221217737, Q := 2141578682880, lo := 789399, hi := 1578795, k := 9900914624965, N0 := 61086159862384743528350250193599346235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (7842473065064874710683939019443, 1)], hprime := hprime_13033, heq := rfl },
  { C := 3380195, D := 1824768, P := 191787896821, Q := 177633899520, lo := 789409, hi := 1578816, k := 821223762625, N0 := 420268125961662949582444542264595775, pe := [(5, 2), (7, 2), (47, 1), (761, 1), (637000703, 1), (15058022384071122319, 1)], hprime := hprime_13034, heq := rfl },
  { C := 3380195, D := 1824768, P := 2311941274493, Q := 2141319398400, lo := 789726, hi := 1579448, k := 9895624276265, N0 := 61071369184578278792028867997778347735, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (149, 1), (2393, 1), (9473, 1), (18287318525487833528089, 1)], hprime := hprime_13035, heq := rfl },
  { C := 3380195, D := 1824768, P := 2311761310979, Q := 2141152715520, lo := 789936, hi := 1579868, k := 9892223337815, N0 := 61061861837373961854847945438150703785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2237, 1), (34667, 1), (4664472010478049509422603, 1)], hprime := hprime_13036, heq := rfl },
  { C := 3380195, D := 1824768, P := 2311501363681, Q := 2140911951360, lo := 790239, hi := 1580475, k := 9887310871165, N0 := 61048130309102907512466814316236572035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (191, 1), (576267195946644684262848514313, 1)], hprime := hprime_13037, heq := rfl },
  { C := 3380195, D := 1824768, P := 2311221420437, Q := 2140652666880, lo := 790566, hi := 1581130, k := 9882020522465, N0 := 61033344236304354256618310008277128735, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (1217, 1), (3581, 1), (13505682818626897746983899, 1)], hprime := hprime_13038, heq := rfl },
  { C := 3380195, D := 1824768, P := 2310841497463, Q := 2140300780800, lo := 791011, hi := 1582019, k := 9874840763515, N0 := 61013280287645167395760909752722244485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (131, 1), (263, 1), (11027, 1), (183089, 1), (295433, 1), (9470830853749, 1)], hprime := hprime_13039, heq := rfl },
  { C := 3380195, D := 1824768, P := 2310621542057, Q := 2140097057280, lo := 791269, hi := 1582535, k := 9870684060965, N0 := 61001665824960671837562188487230358235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1493, 1), (2005183, 1), (5948429, 1), (305968391, 1), (464260529, 1)], hprime := hprime_13040, heq := rfl },
  { C := 3380195, D := 1824768, P := 2310601546111, Q := 2140078536960, lo := 791292, hi := 1582582, k := 9870306178915, N0 := 61000610019538149542536765403318192285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (661, 1), (1118366996267, 1), (3421851119878064857, 1)], hprime := hprime_13041, heq := rfl },
  { C := 3380195, D := 1824768, P := 2310321602867, Q := 2139819252480, lo := 791621, hi := 1583239, k := 9865015830215, N0 := 60985829702999485637279358455185692985, pe := [(5, 1), (7, 1), (13, 2), (19, 1), (29, 1), (31, 1), (53, 1), (113, 1), (10042187, 1), (40161883, 1), (249898823231, 1)], hprime := hprime_13042, heq := rfl },
  { C := 3380195, D := 1824768, P := 2310201627191, Q := 2139708130560, lo := 791762, hi := 1583520, k := 9862748537915, N0 := 60979495829841000092225336178350521285, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (4493, 1), (3196707407, 1), (3321860477550428153, 1)], hprime := hprime_13043, heq := rfl },
  { C := 3380195, D := 1824768, P := 2310061655569, Q := 2139578488320, lo := 791926, hi := 1583849, k := 9860103363565, N0 := 60972106726885981187205000553585878035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (7602937, 1), (93576991, 1), (273369535338588179, 1)], hprime := hprime_13044, heq := rfl },
  { C := 3380195, D := 1824768, P := 2309941679893, Q := 2139467366400, lo := 792067, hi := 1584131, k := 9857836071265, N0 := 60965773566407291466509876045110232735, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (313842643, 1), (60566883723556883719931, 1)], hprime := hprime_13045, heq := rfl },
  { C := 3380195, D := 1824768, P := 1829619061027, Q := 1694590759680, lo := 7921381, hi := 15842759, k := 780731348215, N0 := 38247664138749049913426978619535198985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3899653, 1), (406716401675308066924796663, 1)], hprime := hprime_13046, heq := rfl },
  { C := 3380195, D := 1824768, P := 2309841700163, Q := 2139374764800, lo := 792185, hi := 1584366, k := 9855946661015, N0 := 60960496183940362662980217014071386985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (367, 1), (108257707, 1), (3742720683817393587143, 1)], hprime := hprime_13047, heq := rfl },
  { C := 3380195, D := 1824768, P := 6516631553, Q := 6035702400, lo := 792306, hi := 1584609, k := 27801793565, N0 := 485210725111275863612031289150435, pe := [(5, 1), (7, 1), (13, 1), (146709161, 1), (947652859, 1), (7670302371943, 1)], hprime := hprime_13048, heq := rfl },
  { C := 3380195, D := 1824768, P := 2309721724487, Q := 2139263642880, lo := 792326, hi := 1584649, k := 9853679368715, N0 := 60954163626498423255204159848053802485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2988877, 1), (26438021, 1), (31987413464284755767, 1)], hprime := hprime_13049, heq := rfl },
  { C := 3380195, D := 1824768, P := 2309701728541, Q := 2139245122560, lo := 792349, hi := 1584696, k := 9853301486665, N0 := 60953108232237321628078100861272132535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (91735841, 1), (5028310211, 1), (176760730325489, 1)], hprime := hprime_13050, heq := rfl },
  { C := 3380195, D := 1824768, P := 2309541760973, Q := 2139096960000, lo := 792538, hi := 1585072, k := 9850278430265, N0 := 60944665407077645145389120244723169735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (53301450869, 1), (3647254323578565133037, 1)], hprime := hprime_13051, heq := rfl },
  { C := 3380195, D := 1824768, P := 2309521765027, Q := 2139078439680, lo := 792561, hi := 1585119, k := 9849900548215, N0 := 60943610095048827651842934077367598985, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (77911423, 1), (661978209644479630650557, 1)], hprime := hprime_13052, heq := rfl },
  { C := 3380195, D := 1824768, P := 2309301809621, Q := 2138874716160, lo := 792820, hi := 1585638, k := 9845743845665, N0 := 60932002265768585535753953578914381535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (677, 1), (1749231168283, 1), (18881820470365123, 1)], hprime := hprime_13053, heq := rfl },
  { C := 3380195, D := 1824768, P := 2309221825837, Q := 2138800634880, lo := 792915, hi := 1585826, k := 9844232317465, N0 := 60927781511047020363048445826048693735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (40423, 1), (2335153, 1), (24770292637, 1), (1080570429863, 1)], hprime := hprime_13054, heq := rfl },
  { C := 3380195, D := 1824768, P := 2309121846107, Q := 2138708033280, lo := 793032, hi := 1586062, k := 9842342907215, N0 := 60922505773225774231116243183531831985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (13832395757, 1), (797549419364642420363, 1)], hprime := hprime_13055, heq := rfl },
  { C := 3380195, D := 1824768, P := 2308941882593, Q := 2138541350400, lo := 793245, hi := 1586486, k := 9838941968765, N0 := 60913010020773520128697388162984175235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2202109180319, 1), (1147054220039103989231, 1)], hprime := hprime_13056, heq := rfl },
  { C := 3380195, D := 1824768, P := 2308921886647, Q := 2138522830080, lo := 793268, hi := 1586534, k := 9838564086715, N0 := 60911954982852316413750778060382268485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6311, 1), (301831, 1), (5398873, 1), (17420573, 1), (14098980251, 1)], hprime := hprime_13057, heq := rfl },
  { C := 3380195, D := 1824768, P := 2308861898809, Q := 2138467269120, lo := 793339, hi := 1586675, k := 9837430440565, N0 := 60908789923910228024630862965527281035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (241, 1), (69406271590188046388617289999, 1)], hprime := hprime_13058, heq := rfl },
  { C := 3380195, D := 1824768, P := 2308821906917, Q := 2138430228480, lo := 793386, hi := 1586770, k := 9836674676465, N0 := 60906679930300104728317515579749566735, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (255517, 1), (83063628560728770624768143, 1)], hprime := hprime_13059, heq := rfl },
  { C := 3380195, D := 1824768, P := 2308441983943, Q := 2138078342400, lo := 793835, hi := 1587667, k := 9829494917515, N0 := 60886636813819565041027896245473146485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (16081815191226636972000643478627, 1)], hprime := hprime_13060, heq := rfl },
  { C := 3380195, D := 1824768, P := 2308262020429, Q := 2137911659520, lo := 794048, hi := 1588093, k := 9826093979065, N0 := 60877143857264971480324717085412862535, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (18947, 1), (522991982767, 1), (1254976166129747, 1)], hprime := hprime_13061, heq := rfl },
  { C := 3380195, D := 1824768, P := 2308162040699, Q := 2137819057920, lo := 794166, hi := 1588330, k := 9824204568815, N0 := 60871870312304635577189122960925312785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (17597, 1), (64513, 1), (18605507, 1), (214559033049281, 1)], hprime := hprime_13062, heq := rfl },
  { C := 3380195, D := 1824768, P := 2308142044753, Q := 2137800537600, lo := 794190, hi := 1588377, k := 9823826686765, N0 := 60870815630723329774421961742503169235, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (89, 1), (227, 1), (31676753597, 1), (13647951856286911, 1)], hprime := hprime_13063, heq := rfl },
  { C := 3380195, D := 1824768, P := 2308022069077, Q := 2137689415680, lo := 794332, hi := 1588661, k := 9821559394465, N0 := 60864487733110824602838697677297872735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (641, 1), (5479, 1), (718649908983614180585624851, 1)], hprime := hprime_13064, heq := rfl },
  { C := 3380195, D := 1824768, P := 2307862101509, Q := 2137541253120, lo := 794522, hi := 1589040, k := 9818536338065, N0 := 60856051047961696760780220911230983535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (18797, 1), (56519, 1), (7485713083, 1), (317322095426461, 1)], hprime := hprime_13065, heq := rfl },
  { C := 3380195, D := 1824768, P := 2307802113671, Q := 2137485692160, lo := 794593, hi := 1589182, k := 9817402691915, N0 := 60852887441789961398238058959570415285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (67, 1), (521, 1), (607163761, 1), (7003685469695697301, 1)], hprime := hprime_13066, heq := rfl },
  { C := 3380195, D := 1824768, P := 2307722129887, Q := 2137411610880, lo := 794687, hi := 1589372, k := 9815891163715, N0 := 60848669428144534011528311854241367485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (864861059117389, 1), (224426493638135927, 1)], hprime := hprime_13067, heq := rfl },
  { C := 3380195, D := 1824768, P := 2307602154211, Q := 2137300488960, lo := 794830, hi := 1589656, k := 9813623871415, N0 := 60842342681784006710063267261001459785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (55381, 1), (45557288554946593088336084039, 1)], hprime := hprime_13068, heq := rfl },
  { C := 3380195, D := 1824768, P := 2307322210967, Q := 2137041204480, lo := 795162, hi := 1590321, k := 9808333522715, N0 := 60827581552778307306776184845625440485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (61, 1), (593, 1), (1361, 1), (9551, 1), (173045412684061358723, 1)], hprime := hprime_13069, heq := rfl },
  { C := 3380195, D := 1824768, P := 2307262223129, Q := 2136985643520, lo := 795233, hi := 1590463, k := 9807199876565, N0 := 60824418686697129146452878268799765035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (947, 1), (1949, 1), (10672531, 1), (614241941, 1), (208459643393, 1)], hprime := hprime_13070, heq := rfl },
  { C := 3380195, D := 1824768, P := 2307242227183, Q := 2136967123200, lo := 795257, hi := 1590511, k := 9806821994515, N0 := 60823364416277244011585081147508117485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (379, 1), (751, 1), (38289481, 1), (144060437, 1), (4550981951, 1)], hprime := hprime_13071, heq := rfl },
  { C := 3380195, D := 1824768, P := 2307202235291, Q := 2136930082560, lo := 795304, hi := 1590606, k := 9806066230415, N0 := 60821255902848235119709444511400188785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (218123033, 1), (454395379, 1), (1957443931322549, 1)], hprime := hprime_13072, heq := rfl },
  { C := 3380195, D := 1824768, P := 2307142247453, Q := 2136874521600, lo := 795376, hi := 1590748, k := 9804932584265, N0 := 60818093201231625226545883573426711735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (227, 1), (229, 1), (545621, 1), (679498909, 1), (18694175393221, 1)], hprime := hprime_13073, heq := rfl },
  { C := 3380195, D := 1824768, P := 1829439097513, Q := 1694424076800, lo := 7955256, hi := 15910508, k := 777330409765, N0 := 38240140316470319056358333436846358235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (32390783, 1), (814962510997, 1), (60072144098539, 1)], hprime := hprime_13074, heq := rfl },
  { C := 3380195, D := 1824768, P := 2306962283939, Q := 2136707838720, lo := 795590, hi := 1591176, k := 9801531645815, N0 := 60808605589775500348534437676062875785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (479, 1), (953, 1), (2749, 1), (88861, 1), (785579, 1), (28785485770247, 1)], hprime := hprime_13075, heq := rfl },
  { C := 3380195, D := 1824768, P := 2306822312317, Q := 2136578196480, lo := 795756, hi := 1591509, k := 9798886471465, N0 := 60801226848088282274578077298986731735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (21839989, 1), (115444344201267444122270201, 1)], hprime := hprime_13076, heq := rfl },
  { C := 3380195, D := 1824768, P := 2306722332587, Q := 2136485594880, lo := 795875, hi := 1591747, k := 9796997061215, N0 := 60795956592419311714637395951543149985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (1588242463, 1), (3717429593254863529039, 1)], hprime := hprime_13077, heq := rfl },
  { C := 3380195, D := 1824768, P := 2306462385289, Q := 2136244830720, lo := 796185, hi := 1592366, k := 9792084594565, N0 := 60782254996699681995329971100729127035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (107, 1), (8837, 1), (3184895693821, 1), (12491968858793, 1)], hprime := hprime_13078, heq := rfl },
  { C := 3380195, D := 1824768, P := 2306362405559, Q := 2136152229120, lo := 796304, hi := 1592605, k := 9790195184315, N0 := 60776985563353552771188017947546537285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (774017, 1), (2649250659229, 1), (13809830008267, 1)], hprime := hprime_13079, heq := rfl },
  { C := 3380195, D := 1824768, P := 2306162446099, Q := 2135967025920, lo := 796542, hi := 1593081, k := 9786416363815, N0 := 60766447381930328769403051803065517785, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (2776510442843999, 1), (9973230967909351, 1)], hprime := hprime_13080, heq := rfl },
  { C := 3380195, D := 1824768, P := 2306062466369, Q := 2135874424320, lo := 796661, hi := 1593320, k := 9784526953565, N0 := 60761178633853233991760038811767088035, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (197, 1), (79528997, 1), (1552370021, 1), (2409258995567, 1)], hprime := hprime_13081, heq := rfl },
  { C := 3380195, D := 1824768, P := 2306002478531, Q := 2135818863360, lo := 796733, hi := 1593463, k := 9783393307415, N0 := 60758017494650022636614061442889495785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1404071, 1), (29007133, 1), (61861785772592303513, 1)], hprime := hprime_13082, heq := rfl },
  { C := 3380195, D := 1824768, P := 1788707355511, Q := 1656698184960, lo := 797157497, hi := 1594314990, k := 7584673915, N0 := 36556288521553573356661044187854737285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1114937, 1), (1359641781877847361321749407, 1)], hprime := hprime_13083, heq := rfl },
  { C := 3380195, D := 1824768, P := 2305642551503, Q := 2135485497600, lo := 797163, hi := 1594323, k := 9776591430515, N0 := 60739052386308721310915526437572025485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (25097, 1), (1073435183, 1), (7191835698599082253, 1)], hprime := hprime_13084, heq := rfl },
  { C := 3380195, D := 1824768, P := 2305502579881, Q := 2135355855360, lo := 797330, hi := 1594657, k := 9773946256165, N0 := 60731677865878755427392637457702307035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (2099, 1), (19669156683811612605908851231, 1)], hprime := hprime_13085, heq := rfl },
  { C := 3380195, D := 1824768, P := 1792326621737, Q := 1660050362880, lo := 79735561, hi := 159471120, k := 75981324965, N0 := 36704374417522674460589508777726246235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (31758157, 1), (6846635834423420959838011, 1)], hprime := hprime_13086, heq := rfl },
  { C := 3380195, D := 1824768, P := 2305202640691, Q := 2135078050560, lo := 797689, hi := 1595375, k := 9768278025415, N0 := 60715876829692132887855543714126633785, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (83, 1), (705453604877350071347274273811, 1)], hprime := hprime_13087, heq := rfl },
  { C := 3380195, D := 1824768, P := 2305162648799, Q := 2135041009920, lo := 797737, hi := 1595471, k := 9767522261315, N0 := 60713770180194897690457024318343620285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1483, 1), (1697691542371911665975031260173, 1)], hprime := hprime_13088, heq := rfl },
  { C := 3380195, D := 1824768, P := 2305142652853, Q := 2135022489600, lo := 797761, hi := 1595519, k := 9767144379265, N0 := 60712716869151660780687743423689796735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (733, 1), (38299, 1), (48271, 1), (133725671, 1), (13893123960787, 1)], hprime := hprime_13089, heq := rfl },
  { C := 3380195, D := 1824768, P := 1829319121837, Q := 1694312954880, lo := 7978004, hi := 15956005, k := 775063117465, N0 := 38235124846112585819545267412184293735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (675194837351, 1), (2348259745590167794939, 1)], hprime := hprime_13090, heq := rfl },
  { C := 3380195, D := 1824768, P := 2305042673123, Q := 2134929888000, lo := 797881, hi := 1595758, k := 9765254969015, N0 := 60707450450989283121141126982797510985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1987, 1), (12601, 1), (14363286030834997042374271, 1)], hprime := hprime_13091, heq := rfl },
  { C := 3380195, D := 1824768, P := 2304922697447, Q := 2134818766080, lo := 798024, hi := 1596046, k := 9762987676715, N0 := 60701131050712805086144720924955798485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (33029, 1), (248041, 1), (307249099397901381502451, 1)], hprime := hprime_13092, heq := rfl },
  { C := 3380195, D := 1824768, P := 2304602762311, Q := 2134522440960, lo := 798408, hi := 1596813, k := 9756941563915, N0 := 60684280924740197827271817683932727285, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (51419, 1), (32112673, 1), (143014841, 1), (35639907223, 1)], hprime := hprime_13093, heq := rfl },
  { C := 3380195, D := 1824768, P := 2304542774473, Q := 2134466880000, lo := 798480, hi := 1596957, k := 9755807917765, N0 := 60681121786522567055902745587756882235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (77041900640843, 1), (142627695056486287, 1)], hprime := hprime_13094, heq := rfl },
  { C := 3380195, D := 1824768, P := 2304322819067, Q := 2134263156480, lo := 798744, hi := 1597485, k := 9751651215215, N0 := 60669538983267462925955059801313187985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (571657, 1), (41130512883483442801008761, 1)], hprime := hprime_13095, heq := rfl },
  { C := 3380195, D := 1824768, P := 2304242835283, Q := 2134189075200, lo := 798840, hi := 1597678, k := 9750139687015, N0 := 60665327328918675202755477398269144985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (219983, 1), (601880894343763966521427807, 1)], hprime := hprime_13096, heq := rfl },
  { C := 3380195, D := 1824768, P := 2304202843391, Q := 2134152034560, lo := 798888, hi := 1597774, k := 9749383922915, N0 := 60663221556565804096875601409697856285, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (15349, 1), (807350427903467533632441497, 1)], hprime := hprime_13097, heq := rfl },
  { C := 3380195, D := 1824768, P := 2304062871769, Q := 2134022392320, lo := 799057, hi := 1598110, k := 9746738748565, N0 := 60655851641143749693825590317689693035, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (21136762969156457832070624586911, 1)], hprime := hprime_13098, heq := rfl },
  { C := 3380195, D := 1824768, P := 2304022879877, Q := 2133985351680, lo := 799105, hi := 1598206, k := 9745982984465, N0 := 60653746033255446855105459967970602735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2515187478053304866477522702383189, 1)], hprime := hprime_13099, heq := rfl },
  { C := 3380195, D := 1824768, P := 2303842916363, Q := 2133818668800, lo := 799321, hi := 1598640, k := 9742582046015, N0 := 60644271250035646815554173901078241985, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (47448954303111777149237086367663, 1)], hprime := hprime_13100, heq := rfl },
  { C := 3380195, D := 1824768, P := 2303462993389, Q := 2133466782720, lo := 799779, hi := 1599555, k := 9735402287065, N0 := 60624271360325800013417699978454634535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (780721, 1), (8110971914521121138117057, 1)], hprime := hprime_13101, heq := rfl },
  { C := 3380195, D := 1824768, P := 2303423001497, Q := 2133429742080, lo := 799827, hi := 1599651, k := 9734646522965, N0 := 60622166300652724731896721758242872235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2513877930775563953219851617592489, 1)], hprime := hprime_13102, heq := rfl },
  { C := 3380195, D := 1824768, P := 2303403005551, Q := 2133411221760, lo := 799851, hi := 1599699, k := 9734268640915, N0 := 60621113784521567780066211451374674285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (550489, 1), (13796216661575395119117701, 1)], hprime := hprime_13103, heq := rfl },
  { C := 3380195, D := 1824768, P := 2303363013659, Q := 2133374181120, lo := 799899, hi := 1599796, k := 9733512876815, N0 := 60619008779670015254265148444113644785, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (148921, 1), (221203, 1), (104970997, 1), (3581040625223, 1)], hprime := hprime_13104, heq := rfl },
  { C := 3380195, D := 1824768, P := 2303223042037, Q := 2133244538880, lo := 800068, hi := 1600133, k := 9730867702465, N0 := 60611641550502575881490982786691388735, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (1051, 1), (7509559, 1), (1977997571913958530361, 1)], hprime := hprime_13105, heq := rfl },
  { C := 3380195, D := 1824768, P := 1829199146161, Q := 1694201832960, lo := 8000886, hi := 16001768, k := 772795825165, N0 := 38230109704683989117051692665226626035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1585324889267426461416201230156609, 1)], hprime := hprime_13106, heq := rfl },
  { C := 3380195, D := 1824768, P := 2303103066361, Q := 2133133416960, lo := 800213, hi := 1600423, k := 9728600410165, N0 := 60605327138984668617006861107366361035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (67, 1), (83, 1), (4007, 1), (31333, 1), (1994497, 1), (94986597028793, 1)], hprime := hprime_13107, heq := rfl },
  { C := 3380195, D := 1824768, P := 2303063074469, Q := 2133096376320, lo := 800261, hi := 1600519, k := 9727844646065, N0 := 60603222408240729869805374164858995535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (157, 1), (467, 1), (1579, 1), (2912281711, 1), (122193068263379, 1)], hprime := hprime_13108, heq := rfl },
  { C := 3380195, D := 1824768, P := 2302943098793, Q := 2132985254400, lo := 800406, hi := 1600809, k := 9725577353765, N0 := 60596908435295004651080574189139830235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (116159, 1), (3090382933828104709158765953, 1)], hprime := hprime_13109, heq := rfl },
  { C := 3380195, D := 1824768, P := 2302923102847, Q := 2132966734080, lo := 800430, hi := 1600857, k := 9725199471715, N0 := 60595856138449938722129724734074563485, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (979403, 1), (39090421, 1), (1600810871881432433, 1)], hprime := hprime_13110, heq := rfl },
  { C := 3380195, D := 1824768, P := 2302803127171, Q := 2132855612160, lo := 800575, hi := 1601147, k := 9722932179415, N0 := 60589542549254872793444331249010527785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (89, 1), (2753, 1), (4249897180153, 1), (344697176651237, 1)], hprime := hprime_13111, heq := rfl },
  { C := 3380195, D := 1824768, P := 2302643159603, Q := 2132707449600, lo := 800769, hi := 1601534, k := 9719909123015, N0 := 60581124941995663941916348589798652985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (839, 1), (2111, 1), (163771, 1), (482803, 1), (17938780352728507, 1)], hprime := hprime_13112, heq := rfl },
  { C := 3380195, D := 1824768, P := 2302623163657, Q := 2132688929280, lo := 800793, hi := 1601582, k := 9719531240965, N0 := 60580072782204404902265287167110218235, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (439, 1), (22422893, 1), (5934961474498896006049, 1)], hprime := hprime_13113, heq := rfl },
  { C := 3380195, D := 1824768, P := 1829159154269, Q := 1694164792320, lo := 8008543, hi := 16017082, k := 772040061065, N0 := 38228438063969820557180388033508380535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (349, 1), (349406120724516936878072599957, 1)], hprime := hprime_13114, heq := rfl },
  { C := 3380195, D := 1824768, P := 2302563175819, Q := 2132633368320, lo := 800865, hi := 1601728, k := 9718397594815, N0 := 60576916357652150539032018111995646785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (229, 1), (307, 1), (1657, 1), (142806041915296670958779, 1)], hprime := hprime_13115, heq := rfl },
  { C := 3380195, D := 1824768, P := 2302443200143, Q := 2132522246400, lo := 801010, hi := 1602018, k := 9716130302515, N0 := 60570603755244494213305098460044801485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (67, 1), (94693, 1), (6490110974583604629273029, 1)], hprime := hprime_13116, heq := rfl },
  { C := 3380195, D := 1824768, P := 2302343220413, Q := 2132429644800, lo := 801131, hi := 1602260, k := 9714240892265, N0 := 60565343504503426572248943476109955735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1061, 1), (124585624534799940251589009971, 1)], hprime := hprime_13117, heq := rfl },
  { C := 3380195, D := 1824768, P := 2302263236629, Q := 2132355563520, lo := 801228, hi := 1602454, k := 9712729364065, N0 := 60561135468375140726563765127814277535, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (804619, 1), (40244341, 1), (192444982705001057, 1)], hprime := hprime_13118, heq := rfl },
  { C := 3380195, D := 1824768, P := 2302103269061, Q := 2132207400960, lo := 801422, hi := 1602841, k := 9709706307665, N0 := 60552719834690751080952730134828783535, pe := [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (241, 1), (811, 1), (2339, 1), (3202603, 1), (5975761656744721, 1)], hprime := hprime_13119, heq := rfl },
  { C := 3380195, D := 1824768, P := 2301923305547, Q := 2132040718080, lo := 801640, hi := 1603277, k := 9706305369215, N0 := 60543252945770227865069234732841945985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (34217, 1), (76423, 1), (1084859, 1), (884991658516252831, 1)], hprime := hprime_13120, heq := rfl },
  { C := 3380195, D := 1824768, P := 2301863317709, Q := 2131985157120, lo := 801713, hi := 1603423, k := 9705171723065, N0 := 60540097480594621726934481904365198535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1298039, 1), (44873889737, 1), (43099714368954163, 1)], hprime := hprime_13121, heq := rfl },
  { C := 3380195, D := 1824768, P := 2301803329871, Q := 2131929596160, lo := 801786, hi := 1603568, k := 9704038076915, N0 := 60536942097651299722379601895314550285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1453, 1), (48017, 1), (4700659, 1), (53336831, 1), (143511472471, 1)], hprime := hprime_13122, heq := rfl },
  { C := 3380195, D := 1824768, P := 2301743342033, Q := 2131874035200, lo := 801858, hi := 1603714, k := 9702904430765, N0 := 60533786796940261851404594705690001235, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (146829541, 1), (42422092760204970515743, 1)], hprime := hprime_13123, heq := rfl },
  { C := 3380195, D := 1824768, P := 2301663358249, Q := 2131799953920, lo := 801956, hi := 1603908, k := 9701392902565, N0 := 60529579857242431120117720616408979035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2510038559288510517110417607978809, 1)], hprime := hprime_13124, heq := rfl },
  { C := 3380195, D := 1824768, P := 2301563378519, Q := 2131707352320, lo := 802077, hi := 1604151, k := 9699503492315, N0 := 60524321388200853039958810053372949285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8713, 1), (308521, 1), (11308373, 1), (82563879833697371, 1)], hprime := hprime_13125, heq := rfl },
  { C := 3380195, D := 1824768, P := 2301423406897, Q := 2131577710080, lo := 802247, hi := 1604491, k := 9696858317965, N0 := 60516959915293303017775741755777637235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (797, 1), (6572467190623, 1), (4395179238457591, 1)], hprime := hprime_13126, heq := rfl },
  { C := 3380195, D := 1824768, P := 2301023487977, Q := 2131207303680, lo := 802733, hi := 1605463, k := 9689300676965, N0 := 60495929602525969818934588345431150235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (89, 1), (909258119489004185182417918271, 1)], hprime := hprime_13127, heq := rfl },
  { C := 3380195, D := 1824768, P := 2300963500139, Q := 2131151742720, lo := 802806, hi := 1605609, k := 9688167030815, N0 := 60492775370834625684497927808345890785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (2633, 1), (193381, 1), (150964469791, 1), (2510345424701, 1)], hprime := hprime_13128, heq := rfl },
  { C := 3380195, D := 1824768, P := 2300903512301, Q := 2131096181760, lo := 802879, hi := 1605755, k := 9687033384665, N0 := 60489621221375565683641140090686730535, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (3253, 1), (48239, 1), (371742986504128073564789, 1)], hprime := hprime_13129, heq := rfl },
  { C := 3380195, D := 1824768, P := 2300763540679, Q := 2130966539520, lo := 803050, hi := 1606096, k := 9684388210315, N0 := 60482261859096641756674807491694631285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2551, 1), (20731, 1), (5932202130739, 1), (7994551547201, 1)], hprime := hprime_13130, heq := rfl },
  { C := 3380195, D := 1824768, P := 2300703552841, Q := 2130910978560, lo := 803123, hi := 1606242, k := 9683254564165, N0 := 60479107983745195534417595838789135035, pe := [(5, 1), (7, 3), (13, 2), (53, 1), (941, 1), (4183974751057376113261169377, 1)], hprime := hprime_13131, heq := rfl },
  { C := 3380195, D := 1824768, P := 2300603573111, Q := 2130818376960, lo := 803244, hi := 1606486, k := 9681365153915, N0 := 60473851707564527683055293793782417285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1019, 1), (6447547, 1), (381690774996865734147263, 1)], hprime := hprime_13132, heq := rfl },
  { C := 3380195, D := 1824768, P := 2300543585273, Q := 2130762816000, lo := 803318, hi := 1606632, k := 9680231507765, N0 := 60470698051499172483677742992679852235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (19568250308902153, 1), (128146196567680513, 1)], hprime := hprime_13133, heq := rfl },
  { C := 3380195, D := 1824768, P := 2300423609597, Q := 2130651694080, lo := 803464, hi := 1606925, k := 9677964215465, N0 := 60464390986065314485662259848753019735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (6197, 1), (18661, 1), (2777947351, 1), (16641756162743, 1)], hprime := hprime_13134, heq := rfl },
  { C := 3380195, D := 1824768, P := 2300343625813, Q := 2130577612800, lo := 803561, hi := 1607120, k := 9676452687265, N0 := 60460186458514485006051655129304240735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3323, 1), (42533, 1), (663943261, 1), (26717442991676111, 1)], hprime := hprime_13135, heq := rfl },
  { C := 3380195, D := 1824768, P := 2300303633921, Q := 2130540572160, lo := 803610, hi := 1607218, k := 9675696923165, N0 := 60458084249560593021966267982530584035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (941, 1), (26741262343109, 1), (99631251838926961, 1)], hprime := hprime_13136, heq := rfl },
  { C := 3380195, D := 1824768, P := 2300163662299, Q := 2130410929920, lo := 803781, hi := 1607559, k := 9673051748815, N0 := 60450726806034965545196967836814132785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (50378939549, 1), (138960480359, 1), (358074943649, 1)], hprime := hprime_13137, heq := rfl },
  { C := 3380195, D := 1824768, P := 2300123670407, Q := 2130373889280, lo := 803830, hi := 1607657, k := 9672295984715, N0 := 60448624761545641828271326328892674485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (52361, 1), (47873064229730743231240223999, 1)], hprime := hprime_13138, heq := rfl },
  { C := 3380195, D := 1824768, P := 2300003694731, Q := 2130262767360, lo := 803976, hi := 1607950, k := 9670028692415, N0 := 60442318847363761700374062656931230785, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (61, 1), (255210266031774957517603935479, 1)], hprime := hprime_13139, heq := rfl },
  { C := 3380195, D := 1824768, P := 191695321691, Q := 177548152320, lo := 804209, hi := 1608415, k := 805722013775, N0 := 419862491136263997189830748671688625, pe := [(5, 3), (7, 1), (17, 1), (31, 1), (37, 1), (337, 1), (613, 1), (581902421, 1), (204713341114913, 1)], hprime := hprime_13140, heq := rfl },
  { C := 3380195, D := 1824768, P := 2299703755541, Q := 2129984962560, lo := 804343, hi := 1608683, k := 9664360461665, N0 := 60426555500974033718278677816984357535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (907, 1), (4019, 1), (2039789624797887004950629, 1)], hprime := hprime_13141, heq := rfl },
  { C := 3380195, D := 1824768, P := 2299563783919, Q := 2129855320320, lo := 804514, hi := 1609026, k := 9661715287315, N0 := 60419199976201702691706410124543554285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1388479, 1), (62222920390234044408694549, 1)], hprime := hprime_13142, heq := rfl },
  { C := 3380195, D := 1824768, P := 1828959194809, Q := 1693979589120, lo := 8047054, hi := 16094105, k := 768261240565, N0 := 38220080408614205315023017004424481035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (21397, 1), (7250863, 1), (3385589699, 1), (158808527299, 1)], hprime := hprime_13143, heq := rfl },
  { C := 3380195, D := 1824768, P := 2299343828513, Q := 2129651596800, lo := 804784, hi := 1609564, k := 9657558584765, N0 := 60407642198971736547900019050109383235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3547, 1), (7056454723, 1), (100082206330298556769, 1)], hprime := hprime_13144, heq := rfl },
  { C := 3380195, D := 1824768, P := 2299323832567, Q := 2129633076480, lo := 804808, hi := 1609613, k := 9657180702715, N0 := 60406591546772353290546625983566100485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2504938484211998892413295707384039, 1)], hprime := hprime_13145, heq := rfl },
  { C := 3380195, D := 1824768, P := 2299163864999, Q := 2129484913920, lo := 805004, hi := 1610005, k := 9654157646315, N0 := 60398186658106423766038972728924235285, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (3323, 1), (3473334087618064446179445149, 1)], hprime := hprime_13146, heq := rfl },
  { C := 3380195, D := 1824768, P := 2299143869053, Q := 2129466393600, lo := 805029, hi := 1610054, k := 9653779764265, N0 := 60397136088139324642265452481807051735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (250007, 1), (4652317, 1), (89366213, 1), (1853492806199, 1)], hprime := hprime_13147, heq := rfl },
  { C := 3380195, D := 1824768, P := 2299023893377, Q := 2129355271680, lo := 805176, hi := 1610348, k := 9651512471965, N0 := 60390832860212059544644034244431515235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (157, 1), (1117, 1), (172994537579, 1), (104357112422429, 1)], hprime := hprime_13148, heq := rfl },
  { C := 3380195, D := 1824768, P := 2298923913647, Q := 2129262670080, lo := 805298, hi := 1610594, k := 9649623061715, N0 := 60385580421537984593675797105976093485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (3673, 1), (52691, 1), (680981021483439116441567, 1)], hprime := hprime_13149, heq := rfl },
  { C := 3380195, D := 1824768, P := 2298903917701, Q := 2129244149760, lo := 805323, hi := 1610643, k := 9649245179665, N0 := 60384529961213930981342107284760375535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2287, 1), (1449741822511, 1), (755234101158062837, 1)], hprime := hprime_13150, heq := rfl },
  { C := 3380195, D := 1824768, P := 1828919202917, Q := 1693942548480, lo := 8054802, hi := 16109601, k := 767505476465, N0 := 38218408987186127778031373224509166735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9241, 1), (55995913, 1), (3062739340498157950933, 1)], hprime := hprime_13151, heq := rfl },
  { C := 3380195, D := 1824768, P := 2298563986619, Q := 2128929304320, lo := 805740, hi := 1611477, k := 9642821184815, N0 := 60366673533653849842527218254336856785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (1667, 1), (18092404401539178064287634819, 1)], hprime := hprime_13152, heq := rfl },
  { C := 3380195, D := 1824768, P := 2298503998781, Q := 2128873743360, lo := 805814, hi := 1611625, k := 9641687538665, N0 := 60363522673486155184865343313721664535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2053, 1), (13079766181777, 1), (93217699347286489, 1)], hprime := hprime_13153, heq := rfl },
  { C := 3380195, D := 1824768, P := 1828899206971, Q := 1693924028160, lo := 8058682, hi := 16117360, k := 767127594415, N0 := 38217573290177469698465530137789192785, pe := [(5, 1), (7, 1), (13, 3), (53, 1), (167, 1), (3851, 1), (216877, 1), (3263418901, 1), (20602163279, 1)], hprime := hprime_13154, heq := rfl },
  { C := 3380195, D := 1824768, P := 2298024096077, Q := 2128429255680, lo := 806404, hi := 1612805, k := 9632618369465, N0 := 60338318752506826732445765288139697735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2657, 1), (150299, 1), (26550605021, 1), (7612410110573, 1)], hprime := hprime_13155, heq := rfl },
  { C := 3380195, D := 1824768, P := 2298004100131, Q := 2128410735360, lo := 806429, hi := 1612855, k := 9632240487415, N0 := 60337268703344193788011439564054475785, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (113, 1), (540052623979701137854058622923, 1)], hprime := hprime_13156, heq := rfl },
  { C := 3380195, D := 1824768, P := 2297944112293, Q := 2128355174400, lo := 806503, hi := 1613002, k := 9631106841265, N0 := 60334118610677817710428377604749542735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (3577068920620007, 1), (41143333607744531, 1)], hprime := hprime_13157, heq := rfl },
  { C := 3380195, D := 1824768, P := 2297904120401, Q := 2128318133760, lo := 806552, hi := 1613101, k := 9630351077165, N0 := 60332018594584835955139598976005198035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (107, 1), (942247, 1), (6485867, 1), (6911279, 1), (79083802871, 1)], hprime := hprime_13158, heq := rfl },
  { C := 3380195, D := 1824768, P := 2297724156887, Q := 2128151450880, lo := 806774, hi := 1613544, k := 9626950138715, N0 := 60322568974443980791029395653499192485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5897, 1), (103685325702757, 1), (4091138087369891, 1)], hprime := hprime_13159, heq := rfl },
  { C := 3380195, D := 1824768, P := 2297664169049, Q := 2128095889920, lo := 806848, hi := 1613692, k := 9625816492565, N0 := 60319419265528264003485740184849389035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (80167, 1), (432749, 1), (72100484089753221333323, 1)], hprime := hprime_13160, heq := rfl },
  { C := 3380195, D := 1824768, P := 2297524197427, Q := 2127966247680, lo := 807020, hi := 1614038, k := 9623171318215, N0 := 60312070264517140907583382833545788985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5119, 1), (488575674720358684600988554781, 1)], hprime := hprime_13161, heq := rfl },
  { C := 3380195, D := 1824768, P := 1828839219133, Q := 1693868467200, lo := 8070344, hi := 16140684, k := 765993948265, N0 := 38215066253973018215487916090580003735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (67, 1), (11527, 1), (674017, 1), (184499573, 1), (970601856293, 1)], hprime := hprime_13162, heq := rfl },
  { C := 3380195, D := 1824768, P := 2297344233913, Q := 2127799564800, lo := 807242, hi := 1614482, k := 9619770379765, N0 := 60302622206789684281490763080135668235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (855857, 1), (38102093, 1), (1500579263, 1), (7300320229, 1)], hprime := hprime_13163, heq := rfl },
  { C := 3380195, D := 1824768, P := 2297304242021, Q := 2127762524160, lo := 807292, hi := 1614580, k := 9619014615665, N0 := 60300522738911930083401136580898651535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1935614442551, 1), (41672855774681654189, 1)], hprime := hprime_13164, heq := rfl },
  { C := 3380195, D := 1824768, P := 2297244254183, Q := 2127706963200, lo := 807366, hi := 1614729, k := 9617880969515, N0 := 60297373605622202230916590848231542485, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (126953381, 1), (29528475398536202163857, 1)], hprime := hprime_13165, heq := rfl },
  { C := 3380195, D := 1824768, P := 2297224258237, Q := 2127688442880, lo := 807390, hi := 1614778, k := 9617503087465, N0 := 60296323912799467198661714008326083735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2500365909715922338737786191512589, 1)], hprime := hprime_13166, heq := rfl },
  { C := 3380195, D := 1824768, P := 2297164270399, Q := 2127632881920, lo := 807465, hi := 1614926, k := 9616369441315, N0 := 60293174889152784857616998701560440285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (207199, 1), (6670199, 1), (1809066123366754651159, 1)], hprime := hprime_13167, heq := rfl },
  { C := 3380195, D := 1824768, P := 2297124278507, Q := 2127595841280, lo := 807514, hi := 1615025, k := 9615613677215, N0 := 60291075585739598926687117841175621985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (252093817, 1), (267338968739, 1), (37097214651953, 1)], hprime := hprime_13168, heq := rfl },
  { C := 3380195, D := 1824768, P := 2297064290669, Q := 2127540280320, lo := 807588, hi := 1615173, k := 9614480031065, N0 := 60287926699146723474942190566786810535, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (109, 1), (5372771, 1), (46911234506223607980641, 1)], hprime := hprime_13169, heq := rfl },
  { C := 3380195, D := 1824768, P := 2297044294723, Q := 2127521760000, lo := 807613, hi := 1615223, k := 9614102149015, N0 := 60286877088556272576267186546307450985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (29569, 1), (3377303, 1), (168012885231991642673, 1)], hprime := hprime_13170, heq := rfl },
  { C := 3380195, D := 1824768, P := 2296924319047, Q := 2127410638080, lo := 807761, hi := 1615519, k := 9611834856715, N0 := 60280579616888896829236865668758858485, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (4664431, 1), (6682597, 1), (535340917, 1), (1258834999, 1)], hprime := hprime_13171, heq := rfl },
  { C := 3380195, D := 1824768, P := 2296804343371, Q := 2127299516160, lo := 807910, hi := 1615816, k := 9609567564415, N0 := 60274282474150657616526036068914662785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (149, 1), (311, 1), (6679, 1), (10771, 1), (1291799, 1), (44647007956207, 1)], hprime := hprime_13172, heq := rfl },
  { C := 3380195, D := 1824768, P := 2296704363641, Q := 2127206914560, lo := 808033, hi := 1616063, k := 9607678154165, N0 := 60269035106467437569649956128402025035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1070513, 1), (2334613683741222193833525593, 1)], hprime := hprime_13173, heq := rfl },
  { C := 3380195, D := 1824768, P := 2296644375803, Q := 2127151353600, lo := 808107, hi := 1616212, k := 9606544508015, N0 := 60265886795500551052964138589995907985, pe := [(5, 1), (7, 2), (13, 1), (19, 2), (53, 1), (988960721951225353008394901557, 1)], hprime := hprime_13174, heq := rfl },
  { C := 3380195, D := 1824768, P := 2296564392019, Q := 2127077272320, lo := 808206, hi := 1616410, k := 9605032979815, N0 := 60261689175461588794062850702339461785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (178215139369, 1), (14021983129231202702411, 1)], hprime := hprime_13175, heq := rfl },
  { C := 3380195, D := 1824768, P := 2296524400127, Q := 2127040231680, lo := 808256, hi := 1616509, k := 9604277215715, N0 := 60259590420263630420332121971461971485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (5347, 1), (1305803, 1), (2370140633160845335529, 1)], hprime := hprime_13176, heq := rfl },
  { C := 3380195, D := 1824768, P := 2296464412289, Q := 2126984670720, lo := 808330, hi := 1616658, k := 9603143569565, N0 := 60256442355993596304385922891334152035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (2129, 1), (222766409, 1), (63476469316468639043, 1)], hprime := hprime_13177, heq := rfl },
  { C := 3380195, D := 1824768, P := 2296344436613, Q := 2126873548800, lo := 808479, hi := 1616955, k := 9600876277265, N0 := 60250146474150380473233143189356810735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (8293, 1), (4392853, 1), (14416417, 1), (77987560213393, 1)], hprime := hprime_13178, heq := rfl },
  { C := 3380195, D := 1824768, P := 59611727657, Q := 55212364800, lo := 808537, hi := 1617071, k := 249215179685, N0 := 40602003515541169786805652637492315, pe := [(5, 1), (23, 1), (1109, 1), (21019, 1), (486341, 1), (2858623, 1), (10894524018877, 1)], hprime := hprime_13179, heq := rfl },
  { C := 3380195, D := 1824768, P := 2295924521747, Q := 2126484622080, lo := 809000, hi := 1617997, k := 9592940754215, N0 := 60228113478016075271964408044358240985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2497537361725733994275944766508739, 1)], hprime := hprime_13180, heq := rfl },
  { C := 3380195, D := 1824768, P := 2295904525801, Q := 2126466101760, lo := 809025, hi := 1618046, k := 9592562872165, N0 := 60227064388230090552628598546910843035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (284413, 1), (68441756491, 1), (7547183638822519, 1)], hprime := hprime_13181, heq := rfl },
  { C := 3380195, D := 1824768, P := 2295844537963, Q := 2126410540800, lo := 809099, hi := 1618195, k := 9591429226015, N0 := 60223917173693659150341085267519381985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (4503593, 1), (6230639037356637346278107, 1)], hprime := hprime_13182, heq := rfl },
  { C := 3380195, D := 1824768, P := 2295804546071, Q := 2126373500160, lo := 809149, hi := 1618294, k := 9590673461915, N0 := 60221819076353973845249339092050685285, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (2297, 1), (4401762227, 1), (5040608286372266389, 1)], hprime := hprime_13183, heq := rfl },
  { C := 3380195, D := 1824768, P := 2295664574449, Q := 2126243857920, lo := 809323, hi := 1618642, k := 9588028287565, N0 := 60214476023478069744957782345901594035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (356710263460668047421331017125687, 1)], hprime := hprime_13184, heq := rfl },
  { C := 3380195, D := 1824768, P := 2295544598773, Q := 2126132736000, lo := 809472, hi := 1618941, k := 9585760995265, N0 := 60208182334495764142601611161953564735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (41, 1), (53, 1), (7160680774487, 1), (274326893931239957, 1)], hprime := hprime_13185, heq := rfl },
  { C := 3380195, D := 1824768, P := 2295444619043, Q := 2126040134400, lo := 809596, hi := 1619189, k := 9583871585015, N0 := 60202937844942488771021079901354398985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1789, 1), (1255063, 1), (35866818720061488316567, 1)], hprime := hprime_13186, heq := rfl },
  { C := 3380195, D := 1824768, P := 2295424623097, Q := 2126021614080, lo := 809621, hi := 1619239, k := 9583493702965, N0 := 60201888974442595074564931255709932235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (4796767, 1), (4774718045141884129212563, 1)], hprime := hprime_13187, heq := rfl },
  { C := 3380195, D := 1824768, P := 2295364635259, Q := 2125966053120, lo := 809696, hi := 1619388, k := 9582360056815, N0 := 60198742417764436740916400531727264785, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (8467, 1), (17669482109, 1), (314826225464425001, 1)], hprime := hprime_13188, heq := rfl },
  { C := 3380195, D := 1824768, P := 2295144679853, Q := 2125762329600, lo := 809969, hi := 1619936, k := 9578203354265, N0 := 60187205746820731549277366443325221735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (17573, 1), (634527420337, 1), (223831194091906889, 1)], hprime := hprime_13189, heq := rfl },
  { C := 3380195, D := 1824768, P := 2295064696069, Q := 2125688248320, lo := 810069, hi := 1620135, k := 9576691826065, N0 := 60183010867857907076371839203205415535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (263, 1), (359, 1), (521, 1), (641, 1), (1153, 1), (5743, 1), (178401198911249, 1)], hprime := hprime_13190, heq := rfl },
  { C := 3380195, D := 1824768, P := 2295024704177, Q := 2125651207680, lo := 810119, hi := 1620235, k := 9575936061965, N0 := 60180913483198017595638990796096245235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (831539, 1), (359433293, 1), (8349694480119693607, 1)], hprime := hprime_13191, heq := rfl },
  { C := 3380195, D := 1824768, P := 2295004708231, Q := 2125632687360, lo := 810144, hi := 1620284, k := 9575558179915, N0 := 60179864804573453544202545395779343285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2522843073946499, 1), (989176303967359741, 1)], hprime := hprime_13192, heq := rfl },
  { C := 3380195, D := 1824768, P := 2294824744717, Q := 2125466004480, lo := 810368, hi := 1620733, k := 9572157241465, N0 := 60170427108113797749173900890057721735, pe := [(5, 1), (7, 4), (13, 1), (31, 1), (53, 1), (234660512113249150655187041333, 1)], hprime := hprime_13193, heq := rfl },
  { C := 3380195, D := 1824768, P := 2294724764987, Q := 2125373402880, lo := 810493, hi := 1620982, k := 9570267831215, N0 := 60165184263206205049190826017980539985, pe := [(5, 1), (7, 1), (13, 2), (41, 1), (53, 1), (859, 1), (4451, 1), (85487, 1), (14321217518493659201, 1)], hprime := hprime_13194, heq := rfl },
  { C := 3380195, D := 1824768, P := 2294604789311, Q := 2125262280960, lo := 810642, hi := 1621282, k := 9568000538915, N0 := 60158893150835468965670669842716952285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (34351, 1), (554130565207, 1), (131057258948851687, 1)], hprime := hprime_13195, heq := rfl },
  { C := 3380195, D := 1824768, P := 2294524805527, Q := 2125188199680, lo := 810742, hi := 1621481, k := 9566489010715, N0 := 60154699258660054095723616435710336485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (227, 1), (180146820493524659254422072337, 1)], hprime := hprime_13196, heq := rfl },
  { C := 3380195, D := 1824768, P := 2294404829851, Q := 2125077077760, lo := 810892, hi := 1621781, k := 9564221718415, N0 := 60148408694504545569402612389954076785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (241, 1), (14537, 1), (1518001497568915308085783, 1)], hprime := hprime_13197, heq := rfl },
  { C := 3380195, D := 1824768, P := 2294224866337, Q := 2124910394880, lo := 811117, hi := 1622230, k := 9560820779965, N0 := 60138973465013413781770152467015431235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (2399, 1), (3628399, 1), (921219386518168494599, 1)], hprime := hprime_13198, heq := rfl },
  { C := 3380195, D := 1824768, P := 2294124886607, Q := 2124817793280, lo := 811242, hi := 1622480, k := 9558931369715, N0 := 60133731990643889974784957918706569485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (356231936202386718253517122826377, 1)], hprime := hprime_13199, heq := rfl }]
