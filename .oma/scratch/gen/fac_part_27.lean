-- fac_part_27.lean (t387): gap-table entries 10800..11199 (400 entries).
-- hprime_10800.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_10800 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (167, 1), (644901054637255931397883877873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP28.primeP644901054637255931397883877873

private theorem hprime_10801 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (586213, 1), (15389749449619, 1), (1354986942172417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP586213
  · exact FacP17.primeP15389749449619
  · exact FacP19.primeP1354986942172417

private theorem hprime_10802 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5137853170403, 1), (607758659770182278213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP5137853170403
  · exact FacP23.primeP607758659770182278213

private theorem hprime_10803 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (109, 1), (3821, 1), (59321178691, 1), (139076137742989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP109
  · exact FacP0.primeP3821
  · exact FacP14.primeP59321178691
  · exact FacP18.primeP139076137742989

private theorem hprime_10804 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1117, 1), (49823, 1), (10777457, 1), (167920780758933197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1117
  · exact FacP2.primeP49823
  · exact FacP8.primeP10777457
  · exact FacP20.primeP167920780758933197

private theorem hprime_10805 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2111, 1), (722154415017941464787328603649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2111
  · exact FacP28.primeP722154415017941464787328603649

private theorem hprime_10806 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (14763463667, 1), (18539185363, 1), (11404376625479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP14763463667
  · exact FacP13.primeP18539185363
  · exact FacP16.primeP11404376625479

private theorem hprime_10807 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (367, 2), (338566777, 1), (68449018179769918013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP10.primeP338566777
  · exact FacP22.primeP68449018179769918013

private theorem hprime_10808 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (4019, 1), (3941713188236672712894740473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP4019
  · exact FacP27.primeP3941713188236672712894740473

private theorem hprime_10809 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (7547399, 1), (4645594842792423245010469, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP7.primeP7547399
  · exact FacP26.primeP4645594842792423245010469

private theorem hprime_10810 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (491, 1), (1951, 1), (9739, 1), (1165213851945435008753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP0.primeP1951
  · exact FacP1.primeP9739
  · exact FacP23.primeP1165213851945435008753

private theorem hprime_10811 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5233, 1), (523669, 1), (1138411358187153934755307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5233
  · exact FacP5.primeP523669
  · exact FacP25.primeP1138411358187153934755307

private theorem hprime_10812 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (9851033, 1), (13005301, 1), (399160656487309543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP8.primeP9851033
  · exact FacP8.primeP13005301
  · exact FacP21.primeP399160656487309543

private theorem hprime_10813 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (227, 1), (1320617, 1), (18005881, 1), (3680861179573213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP227
  · exact FacP6.primeP1320617
  · exact FacP8.primeP18005881
  · exact FacP19.primeP3680861179573213

private theorem hprime_10814 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (479, 1), (5689, 1), (29629, 1), (38625687794496269672111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP479
  · exact FacP0.primeP5689
  · exact FacP2.primeP29629
  · exact FacP24.primeP38625687794496269672111

private theorem hprime_10815 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (4801, 1), (4301656267031278278556042609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP4801
  · exact FacP27.primeP4301656267031278278556042609

private theorem hprime_10816 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (36923, 1), (529709293, 1), (6931617003164955737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP2.primeP36923
  · exact FacP11.primeP529709293
  · exact FacP22.primeP6931617003164955737

private theorem hprime_10817 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (76046504774449896904503948305879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP29.primeP76046504774449896904503948305879

private theorem hprime_10818 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (19, 1), (53, 1), (151, 1), (35381, 1), (221452172189, 1), (2830607595521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP2.primeP35381
  · exact FacP14.primeP221452172189
  · exact FacP16.primeP2830607595521

private theorem hprime_10819 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (109, 1), (3241547394091, 1), (304260530975756609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP16.primeP3241547394091
  · exact FacP21.primeP304260530975756609

private theorem hprime_10820 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1492541, 1), (1882667, 1), (35788269863300225077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP6.primeP1492541
  · exact FacP6.primeP1882667
  · exact FacP22.primeP35788269863300225077

private theorem hprime_10821 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (57367, 1), (19295929, 1), (97097631252113438587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP2.primeP57367
  · exact FacP8.primeP19295929
  · exact FacP23.primeP97097631252113438587

private theorem hprime_10822 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1051, 1), (2965176067400498395210260955259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1051
  · exact FacP29.primeP2965176067400498395210260955259

private theorem hprime_10823 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (100514925833453058449375099234369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP100514925833453058449375099234369

private theorem hprime_10824 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (89, 1), (5001311277137661213395881639183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP29.primeP5001311277137661213395881639183

private theorem hprime_10825 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (641, 1), (25448781306186253643852356819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP641
  · exact FacP28.primeP25448781306186253643852356819

private theorem hprime_10826 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (36560827, 1), (2938488927809547169754273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP9.primeP36560827
  · exact FacP25.primeP2938488927809547169754273

private theorem hprime_10827 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10769930753, 1), (29130079871, 1), (4832681914003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP10769930753
  · exact FacP13.primeP29130079871
  · exact FacP16.primeP4832681914003

private theorem hprime_10828 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2074541157925331, 1), (1501673000767245569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP2074541157925331
  · exact FacP21.primeP1501673000767245569

private theorem hprime_10829 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (577939, 1), (1336457, 1), (4033236253533387663643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP577939
  · exact FacP6.primeP1336457
  · exact FacP24.primeP4033236253533387663643

private theorem hprime_10830 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (97711, 1), (6417365790061, 1), (88606417457501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP3.primeP97711
  · exact FacP16.primeP6417365790061
  · exact FacP17.primeP88606417457501

private theorem hprime_10831 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (20731, 1), (150236538690961882439599689319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP20731
  · exact FacP28.primeP150236538690961882439599689319

private theorem hprime_10832 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (691, 1), (23663, 1), (27207520177711959067263689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP691
  · exact FacP1.primeP23663
  · exact FacP26.primeP27207520177711959067263689

private theorem hprime_10833 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (107358201425769942538995115219121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP107358201425769942538995115219121

private theorem hprime_10834 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (15299411, 1), (1800832394773856805794273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP8.primeP15299411
  · exact FacP25.primeP1800832394773856805794273

private theorem hprime_10835 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (34903643, 1), (89182811148393896933340623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP34903643
  · exact FacP26.primeP89182811148393896933340623

private theorem hprime_10836 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (106149401, 1), (228666883, 1), (128236237598165573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP106149401
  · exact FacP10.primeP228666883
  · exact FacP20.primeP128236237598165573

private theorem hprime_10837 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (109, 1), (1502809920005633310634727101559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP28.primeP1502809920005633310634727101559

private theorem hprime_10838 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1123, 1), (223023937197163, 1), (12425453734949141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1123
  · exact FacP18.primeP223023937197163
  · exact FacP19.primeP12425453734949141

private theorem hprime_10839 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (28961, 1), (162683, 1), (422089, 1), (810168609853731727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP28961
  · exact FacP4.primeP162683
  · exact FacP5.primeP422089
  · exact FacP21.primeP810168609853731727

private theorem hprime_10840 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (499, 1), (277597, 1), (31503392230066099361731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP499
  · exact FacP4.primeP277597
  · exact FacP24.primeP31503392230066099361731

private theorem hprime_10841 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3919, 1), (3349601, 1), (183155779, 1), (1294055383968859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3919
  · exact FacP7.primeP3349601
  · exact FacP10.primeP183155779
  · exact FacP19.primeP1294055383968859

private theorem hprime_10842 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (39538638859, 1), (521102115333334870421, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP13.primeP39538638859
  · exact FacP23.primeP521102115333334870421

private theorem hprime_10843 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2741, 1), (1134848537270384614468709191079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2741
  · exact FacP28.primeP1134848537270384614468709191079

private theorem hprime_10844 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67, 1), (12577, 1), (267797, 1), (5805011, 1), (81843641353247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP1.primeP12577
  · exact FacP4.primeP267797
  · exact FacP7.primeP5805011
  · exact FacP17.primeP81843641353247

private theorem hprime_10845 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3108969338669788978961376552767039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3108969338669788978961376552767039

private theorem hprime_10846 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (43609, 1), (46819, 1), (7016455273051460196977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP2.primeP43609
  · exact FacP2.primeP46819
  · exact FacP24.primeP7016455273051460196977

private theorem hprime_10847 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 2), (593, 1), (3190432758842551783478583811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP593
  · exact FacP27.primeP3190432758842551783478583811

private theorem hprime_10848 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (29915981, 1), (294345308251560009488963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP9.primeP29915981
  · exact FacP25.primeP294345308251560009488963

private theorem hprime_10849 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (33289225762139, 1), (93370790221407962251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP33289225762139
  · exact FacP23.primeP93370790221407962251

private theorem hprime_10850 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (43, 1), (40596573204004037408702584711463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP29.primeP40596573204004037408702584711463

private theorem hprime_10851 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (41, 1), (53, 1), (1297, 1), (9871, 1), (24523393, 1), (18572276746366663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP1297
  · exact FacP1.primeP9871
  · exact FacP8.primeP24523393
  · exact FacP20.primeP18572276746366663

private theorem hprime_10852 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7547405339, 1), (11686974583, 1), (35233348767307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP7547405339
  · exact FacP13.primeP11686974583
  · exact FacP17.primeP35233348767307

private theorem hprime_10853 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (7416268079095532333997109103861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP419
  · exact FacP29.primeP7416268079095532333997109103861

private theorem hprime_10854 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3407, 1), (911968492852958405741209813687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3407
  · exact FacP28.primeP911968492852958405741209813687

private theorem hprime_10855 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (138543103, 1), (139292462649296987053883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP10.primeP138543103
  · exact FacP25.primeP139292462649296987053883

private theorem hprime_10856 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (257, 1), (4603, 1), (138224037267637325306056861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP0.primeP4603
  · exact FacP26.primeP138224037267637325306056861

private theorem hprime_10857 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (14699, 1), (16257979263937225188148088807, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP14699
  · exact FacP27.primeP16257979263937225188148088807

private theorem hprime_10858 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (45853, 1), (67740524540632636277562431653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP45853
  · exact FacP28.primeP67740524540632636277562431653

private theorem hprime_10859 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (911, 1), (3409184054204990470726558614949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP911
  · exact FacP29.primeP3409184054204990470726558614949

private theorem hprime_10860 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (919, 1), (2003, 1), (1686932634938929321576975337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP919
  · exact FacP0.primeP2003
  · exact FacP27.primeP1686932634938929321576975337

private theorem hprime_10861 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (895916713, 1), (11491107577, 1), (301604303593589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP895916713
  · exact FacP13.primeP11491107577
  · exact FacP18.primeP301604303593589

private theorem hprime_10862 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (50895917718789457914338519236969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP29.primeP50895917718789457914338519236969

private theorem hprime_10863 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (161167, 1), (5691580787693, 1), (483502732689967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP161167
  · exact FacP16.primeP5691580787693
  · exact FacP18.primeP483502732689967

private theorem hprime_10864 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (131, 1), (42443, 1), (88919, 1), (137771, 1), (2680978940641901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP2.primeP42443
  · exact FacP3.primeP88919
  · exact FacP3.primeP137771
  · exact FacP19.primeP2680978940641901

private theorem hprime_10865 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67, 2), (44726069581, 1), (533159252061487999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP14.primeP44726069581
  · exact FacP21.primeP533159252061487999

private theorem hprime_10866 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (81281, 1), (207319921, 1), (3758697276389306761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP81281
  · exact FacP10.primeP207319921
  · exact FacP21.primeP3758697276389306761

private theorem hprime_10867 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (425557825481, 1), (137590463452215271313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP425557825481
  · exact FacP23.primeP137590463452215271313

private theorem hprime_10868 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (151, 1), (519472589, 1), (648544518049849941671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP151
  · exact FacP11.primeP519472589
  · exact FacP23.primeP648544518049849941671

private theorem hprime_10869 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (69193, 1), (1685759, 1), (94675685193423155537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP3.primeP69193
  · exact FacP6.primeP1685759
  · exact FacP23.primeP94675685193423155537

private theorem hprime_10870 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (29, 1), (53, 1), (1175788208362381789765210080851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP28.primeP1175788208362381789765210080851

private theorem hprime_10871 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (28909, 1), (1632781, 1), (13935277, 1), (673823771313389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP28909
  · exact FacP6.primeP1632781
  · exact FacP8.primeP13935277
  · exact FacP18.primeP673823771313389

private theorem hprime_10872 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (1049, 1), (90599, 1), (796080124244597554675849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP1049
  · exact FacP3.primeP90599
  · exact FacP25.primeP796080124244597554675849

private theorem hprime_10873 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (26066276198010872173728775706381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP26066276198010872173728775706381

private theorem hprime_10874 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11807, 1), (47644331669251, 1), (5514020337334837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP11807
  · exact FacP17.primeP47644331669251
  · exact FacP19.primeP5514020337334837

private theorem hprime_10875 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10318487, 1), (967614091859, 1), (152679501211423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP10318487
  · exact FacP15.primeP967614091859
  · exact FacP18.primeP152679501211423

private theorem hprime_10876 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (949047311, 1), (2547861343, 1), (1282689597007583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP949047311
  · exact FacP12.primeP2547861343
  · exact FacP19.primeP1282689597007583

private theorem hprime_10877 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (489217, 1), (119043611437, 1), (53248785325345271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP489217
  · exact FacP14.primeP119043611437
  · exact FacP20.primeP53248785325345271

private theorem hprime_10878 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (467, 1), (16416997, 1), (176091073, 1), (328123560100481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP8.primeP16416997
  · exact FacP10.primeP176091073
  · exact FacP18.primeP328123560100481

private theorem hprime_10879 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (17689951, 1), (5356074268555642697123627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP8.primeP17689951
  · exact FacP26.primeP5356074268555642697123627

private theorem hprime_10880 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (195599, 1), (51802669, 1), (241148170976135753287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP195599
  · exact FacP9.primeP51802669
  · exact FacP23.primeP241148170976135753287

private theorem hprime_10881 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (3389629, 1), (33336601651, 1), (139288903279003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP7.primeP3389629
  · exact FacP13.primeP33336601651
  · exact FacP18.primeP139288903279003

private theorem hprime_10882 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (235838189, 1), (13146439847998644111725051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP235838189
  · exact FacP26.primeP13146439847998644111725051

private theorem hprime_10883 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (43, 1), (53, 1), (61, 1), (311, 1), (872621, 1), (256189820720881876459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP311
  · exact FacP5.primeP872621
  · exact FacP23.primeP256189820720881876459

private theorem hprime_10884 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (16062910601382023789345617905763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP29.primeP16062910601382023789345617905763

private theorem hprime_10885 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (103140975097, 1), (733071088316663427557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP14.primeP103140975097
  · exact FacP23.primeP733071088316663427557

private theorem hprime_10886 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (701, 1), (24121, 1), (28948639, 1), (1142034277, 1), (5545411453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP701
  · exact FacP1.primeP24121
  · exact FacP9.primeP28948639
  · exact FacP11.primeP1142034277
  · exact FacP12.primeP5545411453

private theorem hprime_10887 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (152671, 1), (84228403181767867431328169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP3.primeP152671
  · exact FacP26.primeP84228403181767867431328169

private theorem hprime_10888 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (13121, 1), (9847363, 1), (23978556156408094042033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP13121
  · exact FacP8.primeP9847363
  · exact FacP24.primeP23978556156408094042033

private theorem hprime_10889 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1852088991439, 1), (1672763245140457792081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP1852088991439
  · exact FacP23.primeP1672763245140457792081

private theorem hprime_10890 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1663, 1), (1087147446857819, 1), (1713543964158797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1663
  · exact FacP18.primeP1087147446857819
  · exact FacP19.primeP1713543964158797

private theorem hprime_10891 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3097621881915331130813256974287259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3097621881915331130813256974287259

private theorem hprime_10892 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (347, 1), (353, 1), (7903747721, 1), (3199316381087814419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP0.primeP353
  · exact FacP12.primeP7903747721
  · exact FacP21.primeP3199316381087814419

private theorem hprime_10893 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (109, 1), (65287, 1), (67157, 1), (1417712519, 1), (182855672177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP2.primeP65287
  · exact FacP3.primeP67157
  · exact FacP11.primeP1417712519
  · exact FacP14.primeP182855672177

private theorem hprime_10894 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (279731, 1), (4514100624601, 1), (21703822558703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP4.primeP279731
  · exact FacP16.primeP4514100624601
  · exact FacP17.primeP21703822558703

private theorem hprime_10895 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (120391, 1), (122327, 1), (23230906903, 1), (1293100765937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP120391
  · exact FacP3.primeP122327
  · exact FacP13.primeP23230906903
  · exact FacP15.primeP1293100765937

private theorem hprime_10896 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (491, 1), (2203, 1), (66565096447843165366107401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP0.primeP2203
  · exact FacP26.primeP66565096447843165366107401

private theorem hprime_10897 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (5330713, 1), (1360056865146765915799909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP7.primeP5330713
  · exact FacP25.primeP1360056865146765915799909

private theorem hprime_10898 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (298060108568219, 1), (195958153758191777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP298060108568219
  · exact FacP20.primeP195958153758191777

private theorem hprime_10899 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (149, 1), (1196939, 1), (2479512789015023317395017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP6.primeP1196939
  · exact FacP25.primeP2479512789015023317395017

private theorem hprime_10900 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (238103476452331674375578730750553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP238103476452331674375578730750553

private theorem hprime_10901 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (10446545325631, 1), (9557570733067122749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP16.primeP10446545325631
  · exact FacP22.primeP9557570733067122749

private theorem hprime_10902 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5540139223, 1), (558660078477597531980383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP5540139223
  · exact FacP25.primeP558660078477597531980383

private theorem hprime_10903 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (1579, 1), (7100477, 1), (1918723993, 1), (2147056114033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP1579
  · exact FacP7.primeP7100477
  · exact FacP12.primeP1918723993
  · exact FacP16.primeP2147056114033

private theorem hprime_10904 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (367, 1), (12938747, 1), (83569237, 1), (15817401017501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP8.primeP12938747
  · exact FacP9.primeP83569237
  · exact FacP17.primeP15817401017501

private theorem hprime_10905 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (83, 1), (249232843, 1), (7871694748363025430899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP10.primeP249232843
  · exact FacP24.primeP7871694748363025430899

private theorem hprime_10906 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227371, 1), (13607029949545157498867456429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP227371
  · exact FacP27.primeP13607029949545157498867456429

private theorem hprime_10907 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (467, 1), (286547, 1), (1778230018539693505572547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP4.primeP286547
  · exact FacP25.primeP1778230018539693505572547

private theorem hprime_10908 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (9059, 1), (10076623, 1), (1783311416695887420733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP9059
  · exact FacP8.primeP10076623
  · exact FacP23.primeP1783311416695887420733

private theorem hprime_10909 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (15077, 1), (7072418541057303833493612223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP15077
  · exact FacP27.primeP7072418541057303833493612223

private theorem hprime_10910 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (107, 1), (197, 1), (4649, 1), (5443, 1), (256517, 1), (681977, 1), (1068968807, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP197
  · exact FacP0.primeP4649
  · exact FacP0.primeP5443
  · exact FacP4.primeP256517
  · exact FacP5.primeP681977
  · exact FacP11.primeP1068968807

private theorem hprime_10911 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (3583, 1), (50762659263516051094917649949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP3583
  · exact FacP28.primeP50762659263516051094917649949

private theorem hprime_10912 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (416769349, 1), (1237333196881, 1), (5995569784511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP416769349
  · exact FacP15.primeP1237333196881
  · exact FacP16.primeP5995569784511

private theorem hprime_10913 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (499, 1), (28679148600577, 1), (4408962658694557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP499
  · exact FacP17.primeP28679148600577
  · exact FacP19.primeP4408962658694557

private theorem hprime_10914 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (3011, 1), (152363, 1), (59633430063456674375051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP3011
  · exact FacP3.primeP152363
  · exact FacP24.primeP59633430063456674375051

private theorem hprime_10915 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (797, 1), (24703183989640221489059287021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP797
  · exact FacP28.primeP24703183989640221489059287021

private theorem hprime_10916 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (732389107, 1), (4220417650679114501437627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP732389107
  · exact FacP25.primeP4220417650679114501437627

private theorem hprime_10917 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (83, 1), (2864633473003114497599801550721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP29.primeP2864633473003114497599801550721

private theorem hprime_10918 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1033, 1), (52859, 1), (8086101750099502128929921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1033
  · exact FacP2.primeP52859
  · exact FacP26.primeP8086101750099502128929921

private theorem hprime_10919 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (1667, 1), (15578525218618931196282873683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP1667
  · exact FacP27.primeP15578525218618931196282873683

private theorem hprime_10920 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (23, 1), (41, 1), (211, 1), (5208071085127736922200679131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP211
  · exact FacP27.primeP5208071085127736922200679131

private theorem hprime_10921 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (347, 1), (7001, 1), (1271855401297515311496433037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP0.primeP7001
  · exact FacP27.primeP1271855401297515311496433037

private theorem hprime_10922 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (907, 1), (34841, 1), (97770759386360670633429907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP907
  · exact FacP2.primeP34841
  · exact FacP26.primeP97770759386360670633429907

private theorem hprime_10923 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (157, 1), (821, 1), (144967, 1), (74163743, 1), (71901767085077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP821
  · exact FacP3.primeP144967
  · exact FacP9.primeP74163743
  · exact FacP17.primeP71901767085077

private theorem hprime_10924 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (349949, 1), (15845432311964664170153423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP4.primeP349949
  · exact FacP26.primeP15845432311964664170153423

private theorem hprime_10925 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (23186381, 1), (7010410709247765137536451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP8.primeP23186381
  · exact FacP26.primeP7010410709247765137536451

private theorem hprime_10926 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (41, 1), (53, 1), (67, 1), (439, 1), (677, 1), (130430562350033101339901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP439
  · exact FacP0.primeP677
  · exact FacP25.primeP130430562350033101339901

private theorem hprime_10927 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (170239, 1), (112327447, 1), (161464194693573979133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP170239
  · exact FacP10.primeP112327447
  · exact FacP23.primeP161464194693573979133

private theorem hprime_10928 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (10499857, 1), (73731720211, 1), (36584952768163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP8.primeP10499857
  · exact FacP14.primeP73731720211
  · exact FacP17.primeP36584952768163

private theorem hprime_10929 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (31, 1), (53, 1), (109, 1), (298918609793, 1), (18078199156461173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP15.primeP298918609793
  · exact FacP20.primeP18078199156461173

private theorem hprime_10930 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (367, 1), (128530533647, 1), (65416939909901892041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP14.primeP128530533647
  · exact FacP22.primeP65416939909901892041

private theorem hprime_10931 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (58633584487, 1), (52627089081042125485097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP58633584487
  · exact FacP24.primeP52627089081042125485097

private theorem hprime_10932 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (89, 1), (487, 1), (107377, 1), (30647455009, 1), (162654428177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP487
  · exact FacP3.primeP107377
  · exact FacP13.primeP30647455009
  · exact FacP14.primeP162654428177

private theorem hprime_10933 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (6277, 1), (28914381594335195340154511671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP6277
  · exact FacP28.primeP28914381594335195340154511671

private theorem hprime_10934 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (11136797396862702943103507126017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP29.primeP11136797396862702943103507126017

private theorem hprime_10935 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (53, 1), (7058808888454006776110869323097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP7058808888454006776110869323097

private theorem hprime_10936 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (99497077535684985081635954961839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP99497077535684985081635954961839

private theorem hprime_10937 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (641, 1), (4811720301229269555358131141149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP641
  · exact FacP29.primeP4811720301229269555358131141149

private theorem hprime_10938 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (12137413, 1), (58562492101, 1), (619880360611229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP12137413
  · exact FacP14.primeP58562492101
  · exact FacP18.primeP619880360611229

private theorem hprime_10939 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (55710588606401, 1), (4258302012615889253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP55710588606401
  · exact FacP21.primeP4258302012615889253

private theorem hprime_10940 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (307, 1), (12721, 1), (208976377, 1), (61947543982894121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP307
  · exact FacP1.primeP12721
  · exact FacP10.primeP208976377
  · exact FacP20.primeP61947543982894121

private theorem hprime_10941 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3083829283229968437231993508161209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3083829283229968437231993508161209

private theorem hprime_10942 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 2), (53, 1), (10398811, 1), (71074043539, 1), (708630572543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP8.primeP10398811
  · exact FacP14.primeP71074043539
  · exact FacP15.primeP708630572543

private theorem hprime_10943 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (10667678909916042056006178468581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP10667678909916042056006178468581

private theorem hprime_10944 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1061070837661561, 1), (152917144878946051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP18.primeP1061070837661561
  · exact FacP20.primeP152917144878946051

private theorem hprime_10945 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4495471, 1), (2587581466609, 1), (265011366175981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP4495471
  · exact FacP16.primeP2587581466609
  · exact FacP18.primeP265011366175981

private theorem hprime_10946 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (440367506131353567129318529280227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP440367506131353567129318529280227

private theorem hprime_10947 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (954227758669, 1), (65920047795869630939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP954227758669
  · exact FacP22.primeP65920047795869630939

private theorem hprime_10948 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109267, 1), (103352243494757, 1), (272912019511811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP109267
  · exact FacP17.primeP103352243494757
  · exact FacP18.primeP272912019511811

private theorem hprime_10949 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (99408203798218167137764178547689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP99408203798218167137764178547689

private theorem hprime_10950 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (43, 1), (53, 1), (489691, 1), (2434408784387, 1), (4624194074503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP5.primeP489691
  · exact FacP16.primeP2434408784387
  · exact FacP16.primeP4624194074503

private theorem hprime_10951 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (167, 1), (3301, 1), (593627, 1), (487903789, 1), (839083903393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP3301
  · exact FacP5.primeP593627
  · exact FacP11.primeP487903789
  · exact FacP15.primeP839083903393

private theorem hprime_10952 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10322797, 1), (1893930517, 1), (157586979617046641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP10322797
  · exact FacP12.primeP1893930517
  · exact FacP20.primeP157586979617046641

private theorem hprime_10953 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1709, 1), (649793, 1), (25750635683, 1), (107736557026859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1709
  · exact FacP5.primeP649793
  · exact FacP13.primeP25750635683
  · exact FacP18.primeP107736557026859

private theorem hprime_10954 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2237, 1), (7206522469961, 1), (191097926768046787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2237
  · exact FacP16.primeP7206522469961
  · exact FacP20.primeP191097926768046787

private theorem hprime_10955 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 2), (449, 1), (18490954844280021039892747721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP27.primeP18490954844280021039892747721

private theorem hprime_10956 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (503, 1), (1549, 1), (208062092087738802865921223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP503
  · exact FacP0.primeP1549
  · exact FacP26.primeP208062092087738802865921223

private theorem hprime_10957 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (1693, 1), (4582237837729628436483927379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP397
  · exact FacP0.primeP1693
  · exact FacP27.primeP4582237837729628436483927379

private theorem hprime_10958 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8933, 1), (185173607117353, 1), (1861662643404841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8933
  · exact FacP18.primeP185173607117353
  · exact FacP19.primeP1861662643404841

private theorem hprime_10959 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3079335200241923678767454655587159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3079335200241923678767454655587159

private theorem hprime_10960 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151667, 1), (20301671924050084925089481927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP151667
  · exact FacP27.primeP20301671924050084925089481927

private theorem hprime_10961 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (971, 1), (10195836047729382458727007219, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP0.primeP971
  · exact FacP27.primeP10195836047729382458727007219

private theorem hprime_10962 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (19423, 1), (30553, 1), (1078205265097, 1), (4811755930913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP19423
  · exact FacP2.primeP30553
  · exact FacP15.primeP1078205265097
  · exact FacP16.primeP4811755930913

private theorem hprime_10963 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (131, 1), (349, 1), (354323, 1), (6130611857799263691937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP349
  · exact FacP4.primeP354323
  · exact FacP24.primeP6130611857799263691937

private theorem hprime_10964 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (24869407, 1), (2814509829673591136923949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP8.primeP24869407
  · exact FacP25.primeP2814509829673591136923949

private theorem hprime_10965 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1779058513, 1), (1730254650596622702339553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1779058513
  · exact FacP25.primeP1730254650596622702339553

private theorem hprime_10966 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (255024487, 1), (12069172360616332833655747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP255024487
  · exact FacP26.primeP12069172360616332833655747

private theorem hprime_10967 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3077886195103372081777718944518059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3077886195103372081777718944518059

private theorem hprime_10968 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (53, 1), (25969, 1), (389579, 1), (886856096273675696423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP25969
  · exact FacP4.primeP389579
  · exact FacP23.primeP886856096273675696423

private theorem hprime_10969 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (286414813, 1), (631993706892065026296059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP10.primeP286414813
  · exact FacP25.primeP631993706892065026296059

private theorem hprime_10970 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (659, 1), (237301, 1), (27595721015638526384677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP659
  · exact FacP4.primeP237301
  · exact FacP24.primeP27595721015638526384677

private theorem hprime_10971 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (367, 1), (148217243, 1), (844207873910701441957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP367
  · exact FacP10.primeP148217243
  · exact FacP23.primeP844207873910701441957

private theorem hprime_10972 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (1301, 1), (3413, 1), (1543151704550175990940357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP0.primeP1301
  · exact FacP0.primeP3413
  · exact FacP25.primeP1543151704550175990940357

private theorem hprime_10973 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (3187, 1), (14824481237, 1), (715569722706323141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3187
  · exact FacP13.primeP14824481237
  · exact FacP21.primeP715569722706323141

private theorem hprime_10974 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (75029173660858764290681907342149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP29.primeP75029173660858764290681907342149

private theorem hprime_10975 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (16537145117203, 1), (185982329528818328503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP16537145117203
  · exact FacP23.primeP185982329528818328503

private theorem hprime_10976 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (5354849, 1), (33785414657244703916831483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP7.primeP5354849
  · exact FacP26.primeP33785414657244703916831483

private theorem hprime_10977 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (43871770820797, 1), (345327025024199849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP17.primeP43871770820797
  · exact FacP21.primeP345327025024199849

private theorem hprime_10978 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (751, 1), (49330092648782707500506860523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP751
  · exact FacP28.primeP49330092648782707500506860523

private theorem hprime_10979 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (151, 1), (5659, 1), (186456936821, 1), (78126238196933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP5659
  · exact FacP14.primeP186456936821
  · exact FacP17.primeP78126238196933

private theorem hprime_10980 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (643369, 1), (32071212611943807479503639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP5.primeP643369
  · exact FacP26.primeP32071212611943807479503639

private theorem hprime_10981 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (148568367973, 1), (20692595712521568901433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP148568367973
  · exact FacP24.primeP20692595712521568901433

private theorem hprime_10982 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (839, 1), (606785989, 1), (3528792143, 1), (55200423763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP839
  · exact FacP11.primeP606785989
  · exact FacP12.primeP3528792143
  · exact FacP14.primeP55200423763

private theorem hprime_10983 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (61, 1), (1249, 1), (23473, 1), (412827631, 1), (219117099136973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP1249
  · exact FacP1.primeP23473
  · exact FacP10.primeP412827631
  · exact FacP18.primeP219117099136973

private theorem hprime_10984 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (661, 1), (3373, 1), (8527, 1), (4844327, 1), (33372714107520607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP661
  · exact FacP0.primeP3373
  · exact FacP0.primeP8527
  · exact FacP7.primeP4844327
  · exact FacP20.primeP33372714107520607

private theorem hprime_10985 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3073396446232396938905896388463689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3073396446232396938905896388463689

private theorem hprime_10986 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (604549063, 1), (5083384199559042644647153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP604549063
  · exact FacP26.primeP5083384199559042644647153

private theorem hprime_10987 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (89, 1), (197, 1), (233586542327, 1), (6305603449863041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP197
  · exact FacP14.primeP233586542327
  · exact FacP19.primeP6305603449863041

private theorem hprime_10988 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (89, 1), (431, 1), (479, 1), (12864027664126307411518313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP431
  · exact FacP0.primeP479
  · exact FacP26.primeP12864027664126307411518313

private theorem hprime_10989 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3072383085501948782233684109824439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3072383085501948782233684109824439

private theorem hprime_10990 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (599, 1), (1106233, 1), (2776727, 1), (59184077, 1), (101826619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP599
  · exact FacP6.primeP1106233
  · exact FacP6.primeP2776727
  · exact FacP9.primeP59184077
  · exact FacP9.primeP101826619

private theorem hprime_10991 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (4025449718727492719392996471453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP29.primeP4025449718727492719392996471453

private theorem hprime_10992 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (3332578913, 1), (21431329631406292483001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP12.primeP3332578913
  · exact FacP24.primeP21431329631406292483001

private theorem hprime_10993 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (8387, 1), (7030265421293, 1), (105634190319293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP8387
  · exact FacP16.primeP7030265421293
  · exact FacP17.primeP105634190319293

private theorem hprime_10994 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (58093336456277, 1), (52855456359933858767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP58093336456277
  · exact FacP22.primeP52855456359933858767

private theorem hprime_10995 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (70853, 1), (76091, 1), (3482030239, 1), (1749810736963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP70853
  · exact FacP3.primeP76091
  · exact FacP12.primeP3482030239
  · exact FacP15.primeP1749810736963

private theorem hprime_10996 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (83, 1), (2175638766152878959318405593719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP28.primeP2175638766152878959318405593719

private theorem hprime_10997 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (236073707583131233204227241667893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP236073707583131233204227241667893

private theorem hprime_10998 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (240788328943399, 1), (439429588614355879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP18.primeP240788328943399
  · exact FacP21.primeP439429588614355879

private theorem hprime_10999 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (23, 1), (53, 1), (367, 1), (379, 1), (26586839, 1), (113565289, 1), (6482160719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP0.primeP379
  · exact FacP8.primeP26586839
  · exact FacP10.primeP113565289
  · exact FacP12.primeP6482160719

private theorem hprime_11000 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (25776193276507407046174069491281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP25776193276507407046174069491281

private theorem hprime_11001 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (719, 1), (20129, 1), (1403559658996640405496389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP719
  · exact FacP1.primeP20129
  · exact FacP25.primeP1403559658996640405496389

private theorem hprime_11002 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (2267, 1), (22890381269399527871932940899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2267
  · exact FacP27.primeP22890381269399527871932940899

private theorem hprime_11003 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (167, 1), (4062889, 1), (30333718101999542437747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP167
  · exact FacP7.primeP4062889
  · exact FacP24.primeP30333718101999542437747

private theorem hprime_11004 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (61, 1), (107, 1), (11458244477965760963220987437, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP107
  · exact FacP27.primeP11458244477965760963220987437

private theorem hprime_11005 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (701, 1), (230799011, 1), (18950883211021076403919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP701
  · exact FacP10.primeP230799011
  · exact FacP24.primeP18950883211021076403919

private theorem hprime_11006 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3065487024338683720704174090371809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3065487024338683720704174090371809

private theorem hprime_11007 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (491, 1), (626598421, 1), (1423344963912239225267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP11.primeP626598421
  · exact FacP23.primeP1423344963912239225267

private theorem hprime_11008 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (43, 1), (53, 1), (1447, 1), (471659, 1), (2489749, 1), (2467447604993947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP1447
  · exact FacP5.primeP471659
  · exact FacP6.primeP2489749
  · exact FacP19.primeP2467447604993947

private theorem hprime_11009 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8293, 1), (369560365400176735657858802863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8293
  · exact FacP28.primeP369560365400176735657858802863

private theorem hprime_11010 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (59, 1), (6911, 1), (663054512669, 1), (9029107775448179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP0.primeP6911
  · exact FacP15.primeP663054512669
  · exact FacP19.primeP9029107775448179

private theorem hprime_11011 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (325541, 1), (9413928008080944474496607849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP325541
  · exact FacP27.primeP9413928008080944474496607849

private theorem hprime_11012 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (3282571, 1), (70337153, 1), (58468840003425989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP7.primeP3282571
  · exact FacP9.primeP70337153
  · exact FacP20.primeP58468840003425989

private theorem hprime_11013 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (701, 1), (55021, 1), (484867, 1), (299843227772180801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP701
  · exact FacP2.primeP55021
  · exact FacP5.primeP484867
  · exact FacP21.primeP299843227772180801

private theorem hprime_11014 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (23789, 1), (298621, 1), (13910874259949187624251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP23789
  · exact FacP4.primeP298621
  · exact FacP24.primeP13910874259949187624251

private theorem hprime_11015 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (743, 1), (368809168339, 1), (11176856250498178907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP743
  · exact FacP15.primeP368809168339
  · exact FacP22.primeP11176856250498178907

private theorem hprime_11016 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1483, 1), (85667, 1), (24106166558484508757369599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1483
  · exact FacP3.primeP85667
  · exact FacP26.primeP24106166558484508757369599

private theorem hprime_11017 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 2), (337, 1), (5221927, 1), (4690445538049568026841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP7.primeP5221927
  · exact FacP24.primeP4690445538049568026841

private theorem hprime_11018 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (105595126488360602429191374188191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP105595126488360602429191374188191

private theorem hprime_11019 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1237419857, 1), (1300496945509757552310737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1237419857
  · exact FacP25.primeP1300496945509757552310737

private theorem hprime_11020 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (911, 1), (26869247, 1), (224562715782003353561, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP0.primeP911
  · exact FacP8.primeP26869247
  · exact FacP23.primeP224562715782003353561

private theorem hprime_11021 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (9972430406747211301100166013727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP29.primeP9972430406747211301100166013727

private theorem hprime_11022 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (1787, 1), (48021101, 1), (89839892146468281731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP397
  · exact FacP0.primeP1787
  · exact FacP9.primeP48021101
  · exact FacP23.primeP89839892146468281731

private theorem hprime_11023 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (108877, 1), (14871803, 1), (28211628390831875657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP3.primeP108877
  · exact FacP8.primeP14871803
  · exact FacP22.primeP28211628390831875657

private theorem hprime_11024 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (49843457, 1), (9557805527, 1), (6424355238505181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP49843457
  · exact FacP13.primeP9557805527
  · exact FacP19.primeP6424355238505181

private theorem hprime_11025 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (191, 1), (8006333, 1), (12429934249189783358723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP7.primeP8006333
  · exact FacP24.primeP12429934249189783358723

private theorem hprime_11026 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (1187, 1), (28964063453207791197863417773, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP1187
  · exact FacP28.primeP28964063453207791197863417773

private theorem hprime_11027 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (1949, 1), (23417, 1), (443934258577110383575783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP1949
  · exact FacP1.primeP23417
  · exact FacP25.primeP443934258577110383575783

private theorem hprime_11028 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10428013739296723, 1), (293352141244793333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP10428013739296723
  · exact FacP21.primeP293352141244793333

private theorem hprime_11029 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (4822889, 1), (349516560073, 1), (19941321465907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP4822889
  · exact FacP15.primeP349516560073
  · exact FacP17.primeP19941321465907

private theorem hprime_11030 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (229, 1), (587, 1), (25163, 1), (25469, 1), (204923, 1), (2023547, 1), (2088139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP0.primeP587
  · exact FacP1.primeP25163
  · exact FacP1.primeP25469
  · exact FacP4.primeP204923
  · exact FacP6.primeP2023547
  · exact FacP6.primeP2088139

private theorem hprime_11031 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (179855274015949014066332813953727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP179855274015949014066332813953727

private theorem hprime_11032 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (6317, 1), (8963, 1), (855228893773, 1), (9019581707119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6317
  · exact FacP0.primeP8963
  · exact FacP15.primeP855228893773
  · exact FacP16.primeP9019581707119

private theorem hprime_11033 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (14382127, 1), (11127035159, 1), (19101477316849313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP14382127
  · exact FacP13.primeP11127035159
  · exact FacP20.primeP19101477316849313

private theorem hprime_11034 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (105402527479757372586765338026871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP105402527479757372586765338026871

private theorem hprime_11035 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (427103, 1), (2234971, 1), (3202019662203773842553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP427103
  · exact FacP6.primeP2234971
  · exact FacP24.primeP3202019662203773842553

private theorem hprime_11036 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9623, 1), (171167, 1), (216588319, 1), (8567539492957541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP9623
  · exact FacP4.primeP171167
  · exact FacP10.primeP216588319
  · exact FacP19.primeP8567539492957541

private theorem hprime_11037 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (167, 1), (311, 1), (1877, 1), (4219, 1), (32866487, 1), (2245898146529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP311
  · exact FacP0.primeP1877
  · exact FacP0.primeP4219
  · exact FacP9.primeP32866487
  · exact FacP16.primeP2245898146529

private theorem hprime_11038 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (1716089, 1), (28402987, 1), (189430028083211623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP6.primeP1716089
  · exact FacP8.primeP28402987
  · exact FacP20.primeP189430028083211623

private theorem hprime_11039 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (308177923, 1), (162565642625987082386063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP10.primeP308177923
  · exact FacP25.primeP162565642625987082386063

private theorem hprime_11040 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3055614577519917539831163811088159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3055614577519917539831163811088159

private theorem hprime_11041 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (631, 1), (4842342851657236204993779747469, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP631
  · exact FacP29.primeP4842342851657236204993779747469

private theorem hprime_11042 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (143281, 1), (570967, 1), (616601809, 1), (3187912325977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP3.primeP143281
  · exact FacP5.primeP570967
  · exact FacP11.primeP616601809
  · exact FacP16.primeP3187912325977

private theorem hprime_11043 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (212304769, 1), (2055824644722659949764473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP212304769
  · exact FacP25.primeP2055824644722659949764473

private theorem hprime_11044 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1787, 1), (4999, 1), (341959449726835906473860153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1787
  · exact FacP0.primeP4999
  · exact FacP27.primeP341959449726835906473860153

private theorem hprime_11045 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (307, 1), (282232770683, 1), (323406260533665191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP307
  · exact FacP15.primeP282232770683
  · exact FacP21.primeP323406260533665191

private theorem hprime_11046 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5639, 1), (6121, 1), (88489027196625629419009231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5639
  · exact FacP0.primeP6121
  · exact FacP26.primeP88489027196625629419009231

private theorem hprime_11047 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (48590459747917, 1), (62852396501630079977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP48590459747917
  · exact FacP22.primeP62852396501630079977

private theorem hprime_11048 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2254938011, 1), (1354180860087010154818849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP2254938011
  · exact FacP25.primeP1354180860087010154818849

private theorem hprime_11049 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6199429, 1), (15546884504087, 1), (31679769121043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP6199429
  · exact FacP17.primeP15546884504087
  · exact FacP17.primeP31679769121043

private theorem hprime_11050 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (53, 1), (3187, 1), (40483, 1), (140032477405911661495391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3187
  · exact FacP2.primeP40483
  · exact FacP25.primeP140032477405911661495391

private theorem hprime_11051 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (8504626681825120675514743742071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP29.primeP8504626681825120675514743742071

private theorem hprime_11052 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (797, 1), (1766159, 1), (6714038014603093363691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP797
  · exact FacP6.primeP1766159
  · exact FacP24.primeP6714038014603093363691

private theorem hprime_11053 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6047, 1), (504785764781859902302078402837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6047
  · exact FacP28.primeP504785764781859902302078402837

private theorem hprime_11054 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2665133, 1), (1145287432756684280931798323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2665133
  · exact FacP27.primeP1145287432756684280931798323

private theorem hprime_11055 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (230693, 1), (3921499, 1), (3373641692532365659687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP230693
  · exact FacP7.primeP3921499
  · exact FacP24.primeP3373641692532365659687

private theorem hprime_11056 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (23827, 1), (1410134653, 1), (1020382188273225301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP1.primeP23827
  · exact FacP11.primeP1410134653
  · exact FacP21.primeP1020382188273225301

private theorem hprime_11057 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (4099, 1), (106339148656787628593819969323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4099
  · exact FacP28.primeP106339148656787628593819969323

private theorem hprime_11058 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (16817434969, 1), (10671687072975089799943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP13.primeP16817434969
  · exact FacP24.primeP10671687072975089799943

private theorem hprime_11059 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2221, 1), (1110709, 1), (43915273, 1), (2121538140405991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2221
  · exact FacP6.primeP1110709
  · exact FacP9.primeP43915273
  · exact FacP19.primeP2121538140405991

private theorem hprime_11060 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (32732437, 1), (76006431509, 1), (1226249530286933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP32732437
  · exact FacP14.primeP76006431509
  · exact FacP19.primeP1226249530286933

private theorem hprime_11061 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3919, 1), (778379169759362767920347436031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3919
  · exact FacP28.primeP778379169759362767920347436031

private theorem hprime_11062 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (109, 1), (39097, 1), (5518637183, 1), (3016403201977807, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP2.primeP39097
  · exact FacP12.primeP5518637183
  · exact FacP19.primeP3016403201977807

private theorem hprime_11063 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (17, 1), (53, 1), (61, 1), (32322522700817825376475797227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP28.primeP32322522700817825376475797227

private theorem hprime_11064 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1381, 1), (27967, 1), (78969330338388312370322807, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1381
  · exact FacP1.primeP27967
  · exact FacP26.primeP78969330338388312370322807

private theorem hprime_11065 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (355096855849350678260730072679541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP29.primeP355096855849350678260730072679541

private theorem hprime_11066 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (4793, 1), (17036901790903, 1), (64284060045341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP4793
  · exact FacP17.primeP17036901790903
  · exact FacP17.primeP64284060045341

private theorem hprime_11067 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 2), (521, 1), (8495314457738833764883456331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP521
  · exact FacP27.primeP8495314457738833764883456331

private theorem hprime_11068 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (821, 1), (2325195407, 1), (23841015899044250161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP821
  · exact FacP12.primeP2325195407
  · exact FacP22.primeP23841015899044250161

private theorem hprime_11069 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (9887, 1), (2829330986585911630356488323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP1.primeP9887
  · exact FacP27.primeP2829330986585911630356488323

private theorem hprime_11070 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (208261319143, 1), (14638999618170562512463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP208261319143
  · exact FacP24.primeP14638999618170562512463

private theorem hprime_11071 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (1321, 1), (3253, 1), (194677719277, 1), (7802828713177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP0.primeP1321
  · exact FacP0.primeP3253
  · exact FacP14.primeP194677719277
  · exact FacP16.primeP7802828713177

private theorem hprime_11072 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12092682961, 1), (252042682996619166009349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP12092682961
  · exact FacP25.primeP252042682996619166009349

private theorem hprime_11073 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (911, 1), (2437, 1), (125882333, 1), (13787157606853459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP911
  · exact FacP0.primeP2437
  · exact FacP10.primeP125882333
  · exact FacP19.primeP13787157606853459

private theorem hprime_11074 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (229, 1), (146051, 1), (309371, 1), (3309166767883987189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP229
  · exact FacP3.primeP146051
  · exact FacP4.primeP309371
  · exact FacP21.primeP3309166767883987189

private theorem hprime_11075 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (347, 1), (719, 1), (14797, 1), (28837, 1), (407331247, 1), (528338857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP0.primeP719
  · exact FacP1.primeP14797
  · exact FacP2.primeP28837
  · exact FacP10.primeP407331247
  · exact FacP11.primeP528338857

private theorem hprime_11076 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (32497, 1), (133283, 1), (4446300049, 1), (158210807280161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP32497
  · exact FacP3.primeP133283
  · exact FacP12.primeP4446300049
  · exact FacP18.primeP158210807280161

private theorem hprime_11077 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (2969, 1), (63097, 1), (331918229863450168929337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2969
  · exact FacP2.primeP63097
  · exact FacP25.primeP331918229863450168929337

private theorem hprime_11078 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (419, 1), (25876888411515365564052502831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP0.primeP419
  · exact FacP28.primeP25876888411515365564052502831

private theorem hprime_11079 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (4113573281189, 1), (38975443155643606399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP16.primeP4113573281189
  · exact FacP22.primeP38975443155643606399

private theorem hprime_11080 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (1519984514707, 1), (9872223986535247709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP15.primeP1519984514707
  · exact FacP22.primeP9872223986535247709

private theorem hprime_11081 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (67, 1), (337, 1), (389953, 1), (20350611383534082573121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP337
  · exact FacP4.primeP389953
  · exact FacP24.primeP20350611383534082573121

private theorem hprime_11082 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3045950223638360917188808216761989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3045950223638360917188808216761989

private theorem hprime_11083 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (8513, 1), (387388073, 1), (54318665993276515073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP8513
  · exact FacP10.primeP387388073
  · exact FacP22.primeP54318665993276515073

private theorem hprime_11084 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (149, 1), (261887, 1), (11148285803477262102050599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP4.primeP261887
  · exact FacP26.primeP11148285803477262102050599

private theorem hprime_11085 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (277, 1), (9191770240249, 1), (7427686749274153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP16.primeP9191770240249
  · exact FacP19.primeP7427686749274153

private theorem hprime_11086 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (247743733, 1), (945318371110030187180371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP247743733
  · exact FacP25.primeP945318371110030187180371

private theorem hprime_11087 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (39827, 1), (16848954593, 1), (12567410948385679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP2.primeP39827
  · exact FacP13.primeP16848954593
  · exact FacP19.primeP12567410948385679

private theorem hprime_11088 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (16651, 1), (2614793, 1), (362283098371908833261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP1.primeP16651
  · exact FacP6.primeP2614793
  · exact FacP23.primeP362283098371908833261

private theorem hprime_11089 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (7591, 1), (264301, 1), (30060253, 1), (2194231898486471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP7591
  · exact FacP4.primeP264301
  · exact FacP9.primeP30060253
  · exact FacP19.primeP2194231898486471

private theorem hprime_11090 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (947, 1), (1657, 1), (3617, 1), (7919, 1), (67715625168714925517, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP947
  · exact FacP0.primeP1657
  · exact FacP0.primeP3617
  · exact FacP0.primeP7919
  · exact FacP22.primeP67715625168714925517

private theorem hprime_11091 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (6373, 1), (18662233627, 1), (882362985993440251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP6373
  · exact FacP13.primeP18662233627
  · exact FacP21.primeP882362985993440251

private theorem hprime_11092 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3907, 1), (384017, 1), (2028232976189548936017631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3907
  · exact FacP4.primeP384017
  · exact FacP25.primeP2028232976189548936017631

private theorem hprime_11093 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (4139, 1), (14957, 1), (205187, 1), (662987527869894229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP4139
  · exact FacP1.primeP14957
  · exact FacP4.primeP205187
  · exact FacP21.primeP662987527869894229

private theorem hprime_11094 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (9817, 1), (44278586593264584150774035231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP9817
  · exact FacP28.primeP44278586593264584150774035231

private theorem hprime_11095 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (228240119, 1), (13329172922368451552359061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP228240119
  · exact FacP26.primeP13329172922368451552359061

private theorem hprime_11096 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (234004612351172297983876967576903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP234004612351172297983876967576903

private theorem hprime_11097 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (191, 1), (13681, 1), (21964439574996382617027143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP1.primeP13681
  · exact FacP26.primeP21964439574996382617027143

private theorem hprime_11098 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (434538841688622167961549757912937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP434538841688622167961549757912937

private theorem hprime_11099 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (37619, 1), (65029, 1), (27558941, 1), (2374556372877571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP2.primeP37619
  · exact FacP2.primeP65029
  · exact FacP8.primeP27558941
  · exact FacP19.primeP2374556372877571

private theorem hprime_11100 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83459, 1), (16545041531, 1), (2202679599538114621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP83459
  · exact FacP13.primeP16545041531
  · exact FacP21.primeP2202679599538114621

private theorem hprime_11101 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (131, 1), (22447, 1), (51169, 1), (15965668193, 1), (97369413247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP1.primeP22447
  · exact FacP2.primeP51169
  · exact FacP13.primeP15965668193
  · exact FacP14.primeP97369413247

private theorem hprime_11102 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (227233, 1), (644867, 1), (506108412815994601339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP4.primeP227233
  · exact FacP5.primeP644867
  · exact FacP23.primeP506108412815994601339

private theorem hprime_11103 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (53, 1), (1223, 1), (6358059929442374163709850573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP1223
  · exact FacP27.primeP6358059929442374163709850573

private theorem hprime_11104 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3981911, 1), (29481191, 1), (25899083863945505459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3981911
  · exact FacP9.primeP29481191
  · exact FacP22.primeP25899083863945505459

private theorem hprime_11105 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (4793, 1), (1014089, 1), (1385507, 1), (34726804997045827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4793
  · exact FacP6.primeP1014089
  · exact FacP6.primeP1385507
  · exact FacP20.primeP34726804997045827

private theorem hprime_11106 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (67129, 1), (405553, 1), (24922231, 1), (73448802148067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP3.primeP67129
  · exact FacP5.primeP405553
  · exact FacP8.primeP24922231
  · exact FacP17.primeP73448802148067

private theorem hprime_11107 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (2179, 1), (52769, 1), (1545277, 1), (243673883, 1), (1432818551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2179
  · exact FacP2.primeP52769
  · exact FacP6.primeP1545277
  · exact FacP10.primeP243673883
  · exact FacP11.primeP1432818551

private theorem hprime_11108 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5347, 1), (568398705249227181568152734287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5347
  · exact FacP28.primeP568398705249227181568152734287

private theorem hprime_11109 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3038891954572731889415732801076359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3038891954572731889415732801076359

private theorem hprime_11110 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (5291497, 1), (764567706299, 1), (107276876682329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP5291497
  · exact FacP15.primeP764567706299
  · exact FacP18.primeP107276876682329

private theorem hprime_11111 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (1049, 1), (5519911813103, 1), (1461192446654683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP0.primeP1049
  · exact FacP16.primeP5519911813103
  · exact FacP19.primeP1461192446654683

private theorem hprime_11112 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4080931, 1), (744280299217511964184814989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP4080931
  · exact FacP27.primeP744280299217511964184814989

private theorem hprime_11113 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (31, 1), (53, 1), (93481, 1), (1242503, 1), (83823317, 1), (31531010671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP3.primeP93481
  · exact FacP6.primeP1242503
  · exact FacP9.primeP83823317
  · exact FacP13.primeP31531010671

private theorem hprime_11114 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3037020726807969855234304769380289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3037020726807969855234304769380289

private theorem hprime_11115 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (239, 1), (109695359, 1), (134982347, 1), (5001979142101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP239
  · exact FacP10.primeP109695359
  · exact FacP10.primeP134982347
  · exact FacP16.primeP5001979142101

private theorem hprime_11116 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (103500737, 1), (4563971051, 1), (6425712569982697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP103500737
  · exact FacP12.primeP4563971051
  · exact FacP19.primeP6425712569982697

private theorem hprime_11117 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (6619, 1), (24135415201384622778977350169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP6619
  · exact FacP28.primeP24135415201384622778977350169

private theorem hprime_11118 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (197, 1), (1483, 1), (125941, 1), (6345548462939824875923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP1483
  · exact FacP3.primeP125941
  · exact FacP24.primeP6345548462939824875923

private theorem hprime_11119 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (821, 1), (1699, 1), (2251, 1), (1266723532537873078567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP821
  · exact FacP0.primeP1699
  · exact FacP0.primeP2251
  · exact FacP23.primeP1266723532537873078567

private theorem hprime_11120 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (326873, 1), (537134267, 1), (315852079405386131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP4.primeP326873
  · exact FacP11.primeP537134267
  · exact FacP21.primeP315852079405386131

private theorem hprime_11121 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5333, 1), (2667548676413, 1), (213280973519836841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5333
  · exact FacP16.primeP2667548676413
  · exact FacP20.primeP213280973519836841

private theorem hprime_11122 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4105727030587153, 1), (738967585773229403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP4105727030587153
  · exact FacP21.primeP738967585773229403

private theorem hprime_11123 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (347, 1), (661, 1), (823796869057, 1), (8066406127028611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP0.primeP661
  · exact FacP15.primeP823796869057
  · exact FacP19.primeP8066406127028611

private theorem hprime_11124 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (258949, 1), (948089, 1), (5149337, 1), (1272095036776127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP258949
  · exact FacP5.primeP948089
  · exact FacP7.primeP5149337
  · exact FacP19.primeP1272095036776127

private theorem hprime_11125 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (159656409274308423873416418625231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP159656409274308423873416418625231

private theorem hprime_11126 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (487, 1), (52336208455136696841236698403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP487
  · exact FacP28.primeP52336208455136696841236698403

private theorem hprime_11127 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 2), (53, 1), (1699, 1), (845918501, 1), (3312598423487296303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1699
  · exact FacP11.primeP845918501
  · exact FacP21.primeP3312598423487296303

private theorem hprime_11128 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (809608139, 1), (320244175075164369208229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP11.primeP809608139
  · exact FacP25.primeP320244175075164369208229

private theorem hprime_11129 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (4129, 1), (5303, 1), (3220116477125180441515549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP4129
  · exact FacP0.primeP5303
  · exact FacP25.primeP3220116477125180441515549

private theorem hprime_11130 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67, 1), (379, 1), (3361, 1), (623008591, 1), (1966064030225597, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP379
  · exact FacP0.primeP3361
  · exact FacP11.primeP623008591
  · exact FacP19.primeP1966064030225597

private theorem hprime_11131 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (1559, 1), (63719, 1), (474761741, 1), (1053617403414379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP1559
  · exact FacP2.primeP63719
  · exact FacP11.primeP474761741
  · exact FacP18.primeP1053617403414379

private theorem hprime_11132 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (151, 1), (3449, 1), (737027579, 1), (1128074796954195637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP3449
  · exact FacP11.primeP737027579
  · exact FacP21.primeP1128074796954195637

private theorem hprime_11133 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (41, 1), (53, 1), (149, 1), (191, 1), (16607, 1), (100298743, 1), (4136479065853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP191
  · exact FacP1.primeP16607
  · exact FacP9.primeP100298743
  · exact FacP16.primeP4136479065853

private theorem hprime_11134 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (107, 1), (10367314537, 1), (30693523625486672539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP107
  · exact FacP13.primeP10367314537
  · exact FacP22.primeP30693523625486672539

private theorem hprime_11135 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (6460598581327670036957097164761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP29.primeP6460598581327670036957097164761

private theorem hprime_11136 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (701, 1), (5807, 1), (7727, 1), (225383, 1), (32872938100593469, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP701
  · exact FacP0.primeP5807
  · exact FacP0.primeP7727
  · exact FacP4.primeP225383
  · exact FacP20.primeP32872938100593469

private theorem hprime_11137 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 2), (31, 1), (53, 1), (116199829389287903498371265779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP28.primeP116199829389287903498371265779

private theorem hprime_11138 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (12570115515565812036485912291579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP29.primeP12570115515565812036485912291579

private theorem hprime_11139 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (1069129359550639, 1), (25073005643910577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP18.primeP1069129359550639
  · exact FacP20.primeP25073005643910577

private theorem hprime_11140 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 5), (17, 1), (53, 1), (1622773, 1), (3844274462143893960109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP6.primeP1622773
  · exact FacP24.primeP3844274462143893960109

private theorem hprime_11141 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (104442169507709360845157530135471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP104442169507709360845157530135471

private theorem hprime_11142 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1283, 1), (337231844267524558629941772769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1283
  · exact FacP28.primeP337231844267524558629941772769

private theorem hprime_11143 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (184597295785963, 1), (125239955458305953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP18.primeP184597295785963
  · exact FacP20.primeP125239955458305953

private theorem hprime_11144 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (24113, 1), (154306699, 1), (12147900500448579241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP1.primeP24113
  · exact FacP10.primeP154306699
  · exact FacP22.primeP12147900500448579241

private theorem hprime_11145 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6353, 1), (702329, 1), (437645052577, 1), (823447989911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6353
  · exact FacP5.primeP702329
  · exact FacP15.primeP437645052577
  · exact FacP15.primeP823447989911

private theorem hprime_11146 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2029, 1), (11027, 1), (232519163, 1), (20066816375478329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP2029
  · exact FacP1.primeP11027
  · exact FacP10.primeP232519163
  · exact FacP20.primeP20066816375478329

private theorem hprime_11147 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (13185191, 1), (229605005009369051314597249, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP13185191
  · exact FacP26.primeP229605005009369051314597249

private theorem hprime_11148 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3027290053054346370164282530093459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3027290053054346370164282530093459

private theorem hprime_11149 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (2129, 1), (4027, 1), (15351410790440841181721401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP2129
  · exact FacP0.primeP4027
  · exact FacP26.primeP15351410790440841181721401

private theorem hprime_11150 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (3029705017, 1), (32221133613499193675057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP12.primeP3029705017
  · exact FacP24.primeP32221133613499193675057

private theorem hprime_11151 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (6427, 1), (18521953872077, 1), (306258696827687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP6427
  · exact FacP17.primeP18521953872077
  · exact FacP18.primeP306258696827687

private theorem hprime_11152 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (97326287, 1), (91437495847, 1), (340005954957301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP97326287
  · exact FacP14.primeP91437495847
  · exact FacP18.primeP340005954957301

private theorem hprime_11153 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (631, 1), (16633, 1), (21289634453, 1), (1041470615575147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP631
  · exact FacP1.primeP16633
  · exact FacP13.primeP21289634453
  · exact FacP18.primeP1041470615575147

private theorem hprime_11154 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (130470663727, 1), (23185957335396691607657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP130470663727
  · exact FacP24.primeP23185957335396691607657

private theorem hprime_11155 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (7741, 1), (3379819, 1), (532811895593214433813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP7741
  · exact FacP7.primeP3379819
  · exact FacP23.primeP532811895593214433813

private theorem hprime_11156 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (587, 1), (2341961248037, 1), (10838325640922737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP587
  · exact FacP16.primeP2341961248037
  · exact FacP19.primeP10838325640922737

private theorem hprime_11157 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (521, 1), (5805298661186225458857773832209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP521
  · exact FacP29.primeP5805298661186225458857773832209

private theorem hprime_11158 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (11282995417, 1), (5057083669852794576539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP11282995417
  · exact FacP24.primeP5057083669852794576539

private theorem hprime_11159 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (166679, 1), (875627, 1), (20716571776766278708723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP166679
  · exact FacP5.primeP875627
  · exact FacP24.primeP20716571776766278708723

private theorem hprime_11160 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (677, 1), (65449211, 1), (521522329, 1), (130816505515403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP677
  · exact FacP9.primeP65449211
  · exact FacP11.primeP521522329
  · exact FacP18.primeP130816505515403

private theorem hprime_11161 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (619, 1), (45013, 1), (1778228538220000233341927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP619
  · exact FacP2.primeP45013
  · exact FacP25.primeP1778228538220000233341927

private theorem hprime_11162 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (728216659, 1), (4150159405595789632968821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP728216659
  · exact FacP25.primeP4150159405595789632968821

private theorem hprime_11163 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (1493, 1), (3823, 1), (41672473, 1), (49641131, 1), (19688527399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1493
  · exact FacP0.primeP3823
  · exact FacP9.primeP41672473
  · exact FacP9.primeP49641131
  · exact FacP13.primeP19688527399

private theorem hprime_11164 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (1559, 1), (20441, 1), (496441544389504573363841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP1559
  · exact FacP1.primeP20441
  · exact FacP25.primeP496441544389504573363841

private theorem hprime_11165 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (6373, 1), (109149376489, 1), (101017233992886829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP6373
  · exact FacP14.primeP109149376489
  · exact FacP20.primeP101017233992886829

private theorem hprime_11166 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (23, 1), (2937670666459, 1), (12605172204179750801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP16.primeP2937670666459
  · exact FacP22.primeP12605172204179750801

private theorem hprime_11167 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (12345847, 1), (291587651137, 1), (17126178727549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP12345847
  · exact FacP15.primeP291587651137
  · exact FacP17.primeP17126178727549

private theorem hprime_11168 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (571, 1), (7419233249027798485710176843, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP571
  · exact FacP27.primeP7419233249027798485710176843

private theorem hprime_11169 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2161, 1), (1729074148853, 1), (808330121533589173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2161
  · exact FacP15.primeP1729074148853
  · exact FacP21.primeP808330121533589173

private theorem hprime_11170 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (89, 1), (6977, 1), (89276276907178069072039297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP6977
  · exact FacP26.primeP89276276907178069072039297

private theorem hprime_11171 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (10746530487464875853258663252569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP29.primeP10746530487464875853258663252569

private theorem hprime_11172 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1904281, 1), (54670021159790104960671761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP6.primeP1904281
  · exact FacP26.primeP54670021159790104960671761

private theorem hprime_11173 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (154246583, 1), (3622279483259, 1), (5402799362647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP154246583
  · exact FacP16.primeP3622279483259
  · exact FacP16.primeP5402799362647

private theorem hprime_11174 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (72503, 1), (19581323, 1), (48408403, 1), (263002859261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP3.primeP72503
  · exact FacP8.primeP19581323
  · exact FacP9.primeP48408403
  · exact FacP15.primeP263002859261

private theorem hprime_11175 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (658895849, 1), (1159357259, 1), (5923907779637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP11.primeP658895849
  · exact FacP11.primeP1159357259
  · exact FacP16.primeP5923907779637

private theorem hprime_11176 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (121296209354633, 1), (50677923880229453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP18.primeP121296209354633
  · exact FacP20.primeP50677923880229453

private theorem hprime_11177 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1663, 1), (1355293, 1), (1339000692286497029519321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1663
  · exact FacP6.primeP1355293
  · exact FacP25.primeP1339000692286497029519321

private theorem hprime_11178 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (11299, 1), (38152843009235576119509243923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP11299
  · exact FacP28.primeP38152843009235576119509243923

private theorem hprime_11179 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1541453, 1), (6474883, 1), (302321010348099207611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1541453
  · exact FacP7.primeP6474883
  · exact FacP23.primeP302321010348099207611

private theorem hprime_11180 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (2399, 1), (174487, 1), (5696771, 1), (47641777, 1), (396385877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP2399
  · exact FacP4.primeP174487
  · exact FacP7.primeP5696771
  · exact FacP9.primeP47641777
  · exact FacP10.primeP396385877

private theorem hprime_11181 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (14861839301544976500490026543113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP14861839301544976500490026543113

private theorem hprime_11182 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (383, 1), (463333147753118655577659887669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP28.primeP463333147753118655577659887669

private theorem hprime_11183 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (20320221734441, 1), (7812255203947246441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP17.primeP20320221734441
  · exact FacP22.primeP7812255203947246441

private theorem hprime_11184 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3121361, 1), (966167689419906621036705049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3121361
  · exact FacP27.primeP966167689419906621036705049

private theorem hprime_11185 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (439, 1), (7487, 1), (21264024457771856424605101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP439
  · exact FacP0.primeP7487
  · exact FacP26.primeP21264024457771856424605101

private theorem hprime_11186 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (197, 1), (84463, 1), (533809, 1), (182309797, 1), (16478871881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP197
  · exact FacP3.primeP84463
  · exact FacP5.primeP533809
  · exact FacP10.primeP182309797
  · exact FacP13.primeP16478871881

private theorem hprime_11187 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (269, 1), (433, 1), (9973, 1), (17242769, 1), (608557437399323521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP269
  · exact FacP0.primeP433
  · exact FacP1.primeP9973
  · exact FacP8.primeP17242769
  · exact FacP21.primeP608557437399323521

private theorem hprime_11188 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3015899, 1), (1553822312639, 1), (643431965136799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3015899
  · exact FacP15.primeP1553822312639
  · exact FacP18.primeP643431965136799

private theorem hprime_11189 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (83, 1), (991, 1), (1051, 1), (571762708728375758197823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP83
  · exact FacP0.primeP991
  · exact FacP0.primeP1051
  · exact FacP25.primeP571762708728375758197823

private theorem hprime_11190 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (11971, 1), (20140943701183, 1), (57618412883189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP11971
  · exact FacP17.primeP20140943701183
  · exact FacP17.primeP57618412883189

private theorem hprime_11191 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1117, 1), (2698760388631156950616761407017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1117
  · exact FacP29.primeP2698760388631156950616761407017

private theorem hprime_11192 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (135379209437, 1), (37803287964277803263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP14.primeP135379209437
  · exact FacP22.primeP37803287964277803263

private theorem hprime_11193 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (691, 1), (2053, 1), (123718597549, 1), (65300792453909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP0.primeP691
  · exact FacP0.primeP2053
  · exact FacP14.primeP123718597549
  · exact FacP17.primeP65300792453909

private theorem hprime_11194 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5197, 1), (6143, 1), (244547, 1), (386009486157401730457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5197
  · exact FacP0.primeP6143
  · exact FacP4.primeP244547
  · exact FacP23.primeP386009486157401730457

private theorem hprime_11195 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (331, 1), (16924883, 1), (21538519, 1), (609075760983827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP8.primeP16924883
  · exact FacP8.primeP21538519
  · exact FacP18.primeP609075760983827

private theorem hprime_11196 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (430419762032543648939768457930637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP430419762032543648939768457930637

private theorem hprime_11197 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (907, 1), (143699, 1), (337853, 1), (53532041, 1), (182575027543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP907
  · exact FacP3.primeP143699
  · exact FacP4.primeP337853
  · exact FacP9.primeP53532041
  · exact FacP14.primeP182575027543

private theorem hprime_11198 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2372309257, 1), (1269742397423414257227037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP2372309257
  · exact FacP25.primeP1269742397423414257227037

private theorem hprime_11199 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (430276427279575820863917545742127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP430276427279575820863917545742127

def facTablePart_27 : List BandCFacEntry := [
  { C := 3380195, D := 1824768, P := 2567469468427, Q := 2377990567680, lo := 589393, hi := 1178784, k := 14724578993215, N0 := 75317313800472477922951233329296513985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (167, 1), (644901054637255931397883877873, 1)], hprime := hprime_10800, heq := rfl },
  { C := 3380195, D := 1824768, P := 193509794239, Q := 179228797440, lo := 589517, hi := 1179031, k := 1109556291235, N0 := 427848633260699460532506070922991965, pe := [(5, 1), (7, 1), (586213, 1), (15389749449619, 1), (1354986942172417, 1)], hprime := hprime_10801, heq := rfl },
  { C := 3380195, D := 1824768, P := 2567189525183, Q := 2377731283200, lo := 589541, hi := 1179079, k := 14719288644515, N0 := 75300890263610734068955233395899067485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5137853170403, 1), (607758659770182278213, 1)], hprime := hprime_10802, heq := rfl },
  { C := 3380195, D := 1824768, P := 1844256093499, Q := 1708147633920, lo := 5895872, hi := 11791740, k := 1057341008815, N0 := 38862079671735907584230994064300872785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (109, 1), (3821, 1), (59321178691, 1), (139076137742989, 1)], hprime := hprime_10803, heq := rfl },
  { C := 3380195, D := 1824768, P := 2567049553561, Q := 2377601640960, lo := 589615, hi := 1179227, k := 14716643470165, N0 := 75292679166743515899526194787846821035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1117, 1), (49823, 1), (10777457, 1), (167920780758933197, 1)], hprime := hprime_10804, heq := rfl },
  { C := 3380195, D := 1824768, P := 1793746333903, Q := 1661365305600, lo := 58974385, hi := 117948766, k := 102810950515, N0 := 36762545099030816931684312203737785485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2111, 1), (722154415017941464787328603649, 1)], hprime := hprime_10805, heq := rfl },
  { C := 3380195, D := 1824768, P := 2566709622479, Q := 2377286795520, lo := 589794, hi := 1179585, k := 14710219475315, N0 := 75272739795426331182532789694330566285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (14763463667, 1), (18539185363, 1), (11404376625479, 1)], hprime := hprime_10806, heq := rfl },
  { C := 3380195, D := 1824768, P := 2566689626533, Q := 2377268275200, lo := 589805, hi := 1179606, k := 14709841593265, N0 := 75271566973463486803348344567079238735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (367, 2), (338566777, 1), (68449018179769918013, 1)], hprime := hprime_10807, heq := rfl },
  { C := 3380195, D := 1824768, P := 2566469671127, Q := 2377064551680, lo := 589921, hi := 1179839, k := 14705684890715, N0 := 75258666534908948945238515509772696485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (4019, 1), (3941713188236672712894740473, 1)], hprime := hprime_10808, heq := rfl },
  { C := 3380195, D := 1824768, P := 2566349695451, Q := 2376953429760, lo := 589984, hi := 1179965, k := 14703417598415, N0 := 75251630398043962628070615334050356785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (7547399, 1), (4645594842792423245010469, 1)], hprime := hprime_10809, heq := rfl },
  { C := 3380195, D := 1824768, P := 2566089748153, Q := 2376712665600, lo := 590122, hi := 1180240, k := 14698505131765, N0 := 75236386563246168996108419753221204235, pe := [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (491, 1), (1951, 1), (9739, 1), (1165213851945435008753, 1)], hprime := hprime_10810, heq := rfl },
  { C := 3380195, D := 1824768, P := 2565989768423, Q := 2376620064000, lo := 590174, hi := 1180346, k := 14696615721515, N0 := 75230523961023822882483862473109718485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5233, 1), (523669, 1), (1138411358187153934755307, 1)], hprime := hprime_10811, heq := rfl },
  { C := 3380195, D := 1824768, P := 2565909784639, Q := 2376545982720, lo := 590217, hi := 1180431, k := 14695104193315, N0 := 75225834043710514258743962287872728285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (9851033, 1), (13005301, 1), (399160656487309543, 1)], hprime := hprime_10812, heq := rfl },
  { C := 3380195, D := 1824768, P := 2565869792747, Q := 2376508942080, lo := 590238, hi := 1180473, k := 14694348429215, N0 := 75223489139875382702593927408204965985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (227, 1), (1320617, 1), (18005881, 1), (3680861179573213, 1)], hprime := hprime_10813, heq := rfl },
  { C := 3380195, D := 1824768, P := 2565569853557, Q := 2376231137280, lo := 590397, hi := 1180790, k := 14688680198465, N0 := 75205903526069254590516864085899820735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (479, 1), (5689, 1), (29629, 1), (38625687794496269672111, 1)], hprime := hprime_10814, heq := rfl },
  { C := 3380195, D := 1824768, P := 2565509865719, Q := 2376175576320, lo := 590428, hi := 1180854, k := 14687546552315, N0 := 75202386650004881368841069879717089285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (4801, 1), (4301656267031278278556042609, 1)], hprime := hprime_10815, heq := rfl },
  { C := 3380195, D := 1824768, P := 2565369894097, Q := 2376045934080, lo := 590503, hi := 1181002, k := 14684901377965, N0 := 75194180925646893259963722140836657235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (36923, 1), (529709293, 1), (6931617003164955737, 1)], hprime := hprime_10816, heq := rfl },
  { C := 3380195, D := 1824768, P := 2565269914367, Q := 2375953332480, lo := 590556, hi := 1181108, k := 14683011967715, N0 := 75188319968070229817936621249247155485, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (76046504774449896904503948305879, 1)], hprime := hprime_10817, heq := rfl },
  { C := 3380195, D := 1824768, P := 2565249918421, Q := 2375934812160, lo := 590566, hi := 1181129, k := 14682634085665, N0 := 75187147803965658507391158677404621535, pe := [(5, 1), (7, 3), (13, 1), (19, 1), (53, 1), (151, 1), (35381, 1), (221452172189, 1), (2830607595521, 1)], hprime := hprime_10818, heq := rfl },
  { C := 3380195, D := 1824768, P := 2565149938691, Q := 2375842210560, lo := 590619, hi := 1181235, k := 14680744675415, N0 := 75181287120496608843963633850568783785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (109, 1), (3241547394091, 1), (304260530975756609, 1)], hprime := hprime_10819, heq := rfl },
  { C := 3380195, D := 1824768, P := 2565089950853, Q := 2375786649600, lo := 590651, hi := 1181299, k := 14679611029265, N0 := 75177770820058224557346949380368746735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1492541, 1), (1882667, 1), (35788269863300225077, 1)], hprime := hprime_10820, heq := rfl },
  { C := 3380195, D := 1824768, P := 2564889991393, Q := 2375601446400, lo := 590757, hi := 1181511, k := 14675832208765, N0 := 75166050412496773455590415953334895235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (57367, 1), (19295929, 1), (97097631252113438587, 1)], hprime := hprime_10821, heq := rfl },
  { C := 3380195, D := 1824768, P := 2564650040041, Q := 2375379202560, lo := 590884, hi := 1181766, k := 14671297624165, N0 := 75151987129496532759320710525810395035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1051, 1), (2965176067400498395210260955259, 1)], hprime := hprime_10822, heq := rfl },
  { C := 3380195, D := 1824768, P := 2564470076527, Q := 2375212519680, lo := 590980, hi := 1181957, k := 14667896685715, N0 := 75141440530685335639707096059141061485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (100514925833453058449375099234369, 1)], hprime := hprime_10823, heq := rfl },
  { C := 3380195, D := 1824768, P := 2564410088689, Q := 2375156958720, lo := 591012, hi := 1182020, k := 14666763039565, N0 := 75137925162212838200328970209103482035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (89, 1), (5001311277137661213395881639183, 1)], hprime := hprime_10824, heq := rfl },
  { C := 3380195, D := 1824768, P := 2564370096797, Q := 2375119918080, lo := 591033, hi := 1182063, k := 14666007275465, N0 := 75135581628915775537176815653204039735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (641, 1), (25448781306186253643852356819, 1)], hprime := hprime_10825, heq := rfl },
  { C := 3380195, D := 1824768, P := 2564310108959, Q := 2375064357120, lo := 591065, hi := 1182127, k := 14664873629315, N0 := 75132066397497084987098477835543292285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (36560827, 1), (2938488927809547169754273, 1)], hprime := hprime_10826, heq := rfl },
  { C := 3380195, D := 1824768, P := 1788847327133, Q := 1656827827200, lo := 591079423, hi := 1182158842, k := 10229848265, N0 := 36562010036018647395440474670753703735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10769930753, 1), (29130079871, 1), (4832681914003, 1)], hprime := hprime_10827, heq := rfl },
  { C := 3380195, D := 1824768, P := 2564190133283, Q := 2374953235200, lo := 591129, hi := 1182254, k := 14662606337015, N0 := 75125036181356556287681420658500094985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2074541157925331, 1), (1501673000767245569, 1)], hprime := hprime_10828, heq := rfl },
  { C := 3380195, D := 1824768, P := 2564170137337, Q := 2374934714880, lo := 591139, hi := 1182275, k := 14662228454965, N0 := 75123864510645689778615195003214156235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (577939, 1), (1336457, 1), (4033236253533387663643, 1)], hprime := hprime_10829, heq := rfl },
  { C := 3380195, D := 1824768, P := 1844096125931, Q := 1707999471360, lo := 5912264, hi := 11824525, k := 1054317952415, N0 := 38855338287356477624830562586695090785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (97711, 1), (6417365790061, 1), (88606417457501, 1)], hprime := hprime_10830, heq := rfl },
  { C := 3380195, D := 1824768, P := 2563890194093, Q := 2374675430400, lo := 591288, hi := 1182573, k := 14656938106265, N0 := 75107462080070206876786552055848837735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (20731, 1), (150236538690961882439599689319, 1)], hprime := hprime_10831, heq := rfl },
  { C := 3380195, D := 1824768, P := 2563710230579, Q := 2374508747520, lo := 591384, hi := 1182764, k := 14653537167815, N0 := 75096918606085806833208104727371273785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (691, 1), (23663, 1), (27207520177711959067263689, 1)], hprime := hprime_10832, heq := rfl },
  { C := 3380195, D := 1824768, P := 2563410291389, Q := 2374230942720, lo := 591543, hi := 1183084, k := 14647868937065, N0 := 75079347794090822765508148901763984535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (107358201425769942538995115219121, 1)], hprime := hprime_10833, heq := rfl },
  { C := 3380195, D := 1824768, P := 2563390295443, Q := 2374212422400, lo := 591554, hi := 1183105, k := 14647491055015, N0 := 75078176479719854168621372130657808985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (15299411, 1), (1800832394773856805794273, 1)], hprime := hprime_10834, heq := rfl },
  { C := 3380195, D := 1824768, P := 2563170340037, Q := 2374008698880, lo := 591671, hi := 1183339, k := 14643334352465, N0 := 75065292624675949915785894990947938735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (34903643, 1), (89182811148393896933340623, 1)], hprime := hprime_10835, heq := rfl },
  { C := 3380195, D := 1824768, P := 2563110352199, Q := 2373953137920, lo := 591703, hi := 1183403, k := 14642200706315, N0 := 75061779037902942037305013561809175285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (106149401, 1), (228666883, 1), (128236237598165573, 1)], hprime := hprime_10836, heq := rfl },
  { C := 3380195, D := 1824768, P := 2562970380577, Q := 2373823495680, lo := 591778, hi := 1183552, k := 14639555531965, N0 := 75053580988558139729215795636031335235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (109, 1), (1502809920005633310634727101559, 1)], hprime := hprime_10837, heq := rfl },
  { C := 3380195, D := 1824768, P := 2562850404901, Q := 2373712373760, lo := 591842, hi := 1183680, k := 14637288239665, N0 := 75046554445459635663033057726687235535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1123, 1), (223023937197163, 1), (12425453734949141, 1)], hprime := hprime_10838, heq := rfl },
  { C := 3380195, D := 1824768, P := 1844036138093, Q := 1707943910400, lo := 5918435, hi := 11836868, k := 1053184306265, N0 := 38852810418973378968285167618207437735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (28961, 1), (162683, 1), (422089, 1), (810168609853731727, 1)], hprime := hprime_10839, heq := rfl },
  { C := 3380195, D := 1824768, P := 2562610453549, Q := 2373490129920, lo := 591970, hi := 1183936, k := 14632753655065, N0 := 75032502346050037133626055741112226535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (499, 1), (277597, 1), (31503392230066099361731, 1)], hprime := hprime_10840, heq := rfl },
  { C := 3380195, D := 1824768, P := 2562550465711, Q := 2373434568960, lo := 592002, hi := 1184000, k := 14631620008915, N0 := 75028989526778347835223987293283722285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3919, 1), (3349601, 1), (183155779, 1), (1294055383968859, 1)], hprime := hprime_10841, heq := rfl },
  { C := 3380195, D := 1824768, P := 2562490477873, Q := 2373379008000, lo := 592034, hi := 1184064, k := 14630486362765, N0 := 75025476789738942670401791664881317235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (39538638859, 1), (521102115333334870421, 1)], hprime := hprime_10842, heq := rfl },
  { C := 3380195, D := 1824768, P := 2562270522467, Q := 2373175284480, lo := 592151, hi := 1184299, k := 14626329660215, N0 := 75012597457470665764459319593606902985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2741, 1), (1134848537270384614468709191079, 1)], hprime := hprime_10843, heq := rfl },
  { C := 3380195, D := 1824768, P := 2561670644087, Q := 2372619674880, lo := 592472, hi := 1184940, k := 14614993198715, N0 := 74977477625035993027725705090308612485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67, 1), (12577, 1), (267797, 1), (5805011, 1), (81843641353247, 1)], hprime := hprime_10844, heq := rfl },
  { C := 3380195, D := 1824768, P := 2561590660303, Q := 2372545593600, lo := 592514, hi := 1185026, k := 14613481670515, N0 := 74972795602021961227653595569977145485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3108969338669788978961376552767039, 1)], hprime := hprime_10845, heq := rfl },
  { C := 3380195, D := 1824768, P := 2561470684627, Q := 2372434471680, lo := 592579, hi := 1185154, k := 14611214378215, N0 := 74965772841608527306145007354233608985, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (43609, 1), (46819, 1), (7016455273051460196977, 1)], hprime := hprime_10846, heq := rfl },
  { C := 3380195, D := 1824768, P := 2561370704897, Q := 2372341870080, lo := 592632, hi := 1185261, k := 14609324967965, N0 := 74959920792529311668604128567138187235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 2), (593, 1), (3190432758842551783478583811, 1)], hprime := hprime_10847, heq := rfl },
  { C := 3380195, D := 1824768, P := 2561350708951, Q := 2372323349760, lo := 592643, hi := 1185283, k := 14608947085915, N0 := 74958750410124229918955910416194469285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (29915981, 1), (294345308251560009488963, 1)], hprime := hprime_10848, heq := rfl },
  { C := 3380195, D := 1824768, P := 2561290721113, Q := 2372267788800, lo := 592675, hi := 1185347, k := 14607813439765, N0 := 74955239317730507425731171176314048235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (33289225762139, 1), (93370790221407962251, 1)], hprime := hprime_10849, heq := rfl },
  { C := 3380195, D := 1824768, P := 193472764187, Q := 179194498560, lo := 592717, hi := 1185430, k := 1103355591695, N0 := 427684898704182534100681729935262705, pe := [(5, 1), (7, 2), (43, 1), (40596573204004037408702584711463, 1)], hprime := hprime_10850, heq := rfl },
  { C := 3380195, D := 1824768, P := 2561170745437, Q := 2372156666880, lo := 592739, hi := 1185475, k := 14605546147465, N0 := 74948217379639914840021311154831503735, pe := [(5, 1), (7, 1), (13, 2), (41, 1), (53, 1), (1297, 1), (9871, 1), (24523393, 1), (18572276746366663, 1)], hprime := hprime_10851, heq := rfl },
  { C := 3380195, D := 1824768, P := 2561110757599, Q := 2372101105920, lo := 592771, hi := 1185539, k := 14604412501315, N0 := 74944706533943044747536190373229380285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7547405339, 1), (11686974583, 1), (35233348767307, 1)], hprime := hprime_10852, heq := rfl },
  { C := 3380195, D := 1824768, P := 2560950790031, Q := 2371952943360, lo := 592857, hi := 1185711, k := 14601389444915, N0 := 74935344680775891376188579850595758285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (7416268079095532333997109103861, 1)], hprime := hprime_10853, heq := rfl },
  { C := 3380195, D := 1824768, P := 2560810818409, Q := 2371823301120, lo := 592932, hi := 1185861, k := 14598744270565, N0 := 74927153538942956288808678756610251035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3407, 1), (911968492852958405741209813687, 1)], hprime := hprime_10854, heq := rfl },
  { C := 3380195, D := 1824768, P := 2560770826517, Q := 2371786260480, lo := 592953, hi := 1185904, k := 14597988506465, N0 := 74924813294937258968851436977754776735, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (138543103, 1), (139292462649296987053883, 1)], hprime := hprime_10855, heq := rfl },
  { C := 3380195, D := 1824768, P := 2560690842733, Q := 2371712179200, lo := 592996, hi := 1185990, k := 14596476978265, N0 := 74920132916568909840376783845945293735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (257, 1), (4603, 1), (138224037267637325306056861, 1)], hprime := hprime_10856, heq := rfl },
  { C := 3380195, D := 1824768, P := 2560650850841, Q := 2371675138560, lo := 593018, hi := 1186032, k := 14595721214165, N0 := 74917792782206258031859372492991285035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (14699, 1), (16257979263937225188148088807, 1)], hprime := hprime_10857, heq := rfl },
  { C := 3380195, D := 1824768, P := 2560410899489, Q := 2371452894720, lo := 593146, hi := 1186290, k := 14591186629565, N0 := 74903752743531665760833717356577492035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (45853, 1), (67740524540632636277562431653, 1)], hprime := hprime_10858, heq := rfl },
  { C := 3380195, D := 1824768, P := 2560270927867, Q := 2371323252480, lo := 593222, hi := 1186440, k := 14588541455215, N0 := 74895563328576697478631145470540067985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (911, 1), (3409184054204990470726558614949, 1)], hprime := hprime_10859, heq := rfl },
  { C := 3380195, D := 1824768, P := 2560050972461, Q := 2371119528960, lo := 593340, hi := 1186676, k := 14584384752665, N0 := 74882695152488301361691419234739778535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (919, 1), (2003, 1), (1686932634938929321576975337, 1)], hprime := hprime_10860, heq := rfl },
  { C := 3380195, D := 1824768, P := 2559970988677, Q := 2371045447680, lo := 593383, hi := 1186762, k := 14582873224465, N0 := 74878016089836498370494731213747882735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (895916713, 1), (11491107577, 1), (301604303593589, 1)], hprime := hprime_10861, heq := rfl },
  { C := 3380195, D := 1824768, P := 2559811021109, Q := 2370897285120, lo := 593469, hi := 1186934, k := 14579850168065, N0 := 74868658403105074433860676875369953535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (50895917718789457914338519236969, 1)], hprime := hprime_10862, heq := rfl },
  { C := 3380195, D := 1824768, P := 2559791025163, Q := 2370878764800, lo := 593479, hi := 1186956, k := 14579472286015, N0 := 74867488733379788508571356492785761985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (161167, 1), (5691580787693, 1), (483502732689967, 1)], hprime := hprime_10863, heq := rfl },
  { C := 3380195, D := 1824768, P := 2559691045433, Q := 2370786163200, lo := 593533, hi := 1187063, k := 14577582875765, N0 := 74861640521807165771424542612241636235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (131, 1), (42443, 1), (88919, 1), (137771, 1), (2680978940641901, 1)], hprime := hprime_10864, heq := rfl },
  { C := 3380195, D := 1824768, P := 2559671049487, Q := 2370767642880, lo := 593544, hi := 1187085, k := 14577204993715, N0 := 74860470906903402601855137442608177485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67, 2), (44726069581, 1), (533159252061487999, 1)], hprime := hprime_10865, heq := rfl },
  { C := 3380195, D := 1824768, P := 2559371110297, Q := 2370489838080, lo := 593705, hi := 1187407, k := 14571536762965, N0 := 74842927779777410172712364157120952235, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (81281, 1), (207319921, 1), (3758697276389306761, 1)], hprime := hprime_10866, heq := rfl },
  { C := 3380195, D := 1824768, P := 2559251134621, Q := 2370378716160, lo := 593770, hi := 1187536, k := 14569269470665, N0 := 74835911104553002136114364578908756535, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (425557825481, 1), (137590463452215271313, 1)], hprime := hprime_10867, heq := rfl },
  { C := 3380195, D := 1824768, P := 2559211142729, Q := 2370341675520, lo := 593791, hi := 1187579, k := 14568513706565, N0 := 74833572285906896464874918336772335035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (151, 1), (519472589, 1), (648544518049849941671, 1)], hprime := hprime_10868, heq := rfl },
  { C := 3380195, D := 1824768, P := 2559191146783, Q := 2370323155200, lo := 593802, hi := 1187601, k := 14568135824515, N0 := 74832402890289224318185174018941807485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (69193, 1), (1685759, 1), (94675685193423155537, 1)], hprime := hprime_10869, heq := rfl },
  { C := 3380195, D := 1824768, P := 2559091167053, Q := 2370230553600, lo := 593856, hi := 1187708, k := 14566246414265, N0 := 74826556049254670474036240462166001735, pe := [(5, 1), (7, 2), (13, 2), (29, 1), (53, 1), (1175788208362381789765210080851, 1)], hprime := hprime_10870, heq := rfl },
  { C := 3380195, D := 1824768, P := 2558951195431, Q := 2370100911360, lo := 593931, hi := 1187859, k := 14563601239915, N0 := 74818370855556954382267139973335003285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (28909, 1), (1632781, 1), (13935277, 1), (673823771313389, 1)], hprime := hprime_10871, heq := rfl },
  { C := 3380195, D := 1824768, P := 2558711244079, Q := 2369878667520, lo := 594060, hi := 1188118, k := 14559066655315, N0 := 74804340136541230583627071038545786285, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (1049, 1), (90599, 1), (796080124244597554675849, 1)], hprime := hprime_10872, heq := rfl },
  { C := 3380195, D := 1824768, P := 2558671252187, Q := 2369841626880, lo := 594082, hi := 1188161, k := 14558310891215, N0 := 74802001811288829713866861712965959985, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (26066276198010872173728775706381, 1)], hprime := hprime_10873, heq := rfl },
  { C := 3380195, D := 1824768, P := 2558651256241, Q := 2369823106560, lo := 594093, hi := 1188182, k := 14557933009165, N0 := 74800832662368009967916735853413730035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11807, 1), (47644331669251, 1), (5514020337334837, 1)], hprime := hprime_10874, heq := rfl },
  { C := 3380195, D := 1824768, P := 1793706342011, Q := 1661328264960, lo := 59409792, hi := 118819580, k := 102055186415, N0 := 36760905857836597002282898425902624785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10318487, 1), (967614091859, 1), (152679501211423, 1)], hprime := hprime_10875, heq := rfl },
  { C := 3380195, D := 1824768, P := 2558551276511, Q := 2369730504960, lo := 594147, hi := 1188290, k := 14556043598915, N0 := 74794987054817718127465894588029412285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (949047311, 1), (2547861343, 1), (1282689597007583, 1)], hprime := hprime_10876, heq := rfl },
  { C := 3380195, D := 1824768, P := 2558351317051, Q := 2369545301760, lo := 594254, hi := 1188506, k := 14552264778415, N0 := 74783296524986168893063152219144936785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (489217, 1), (119043611437, 1), (53248785325345271, 1)], hprime := hprime_10877, heq := rfl },
  { C := 3380195, D := 1824768, P := 2558251337321, Q := 2369452700160, lo := 594308, hi := 1188614, k := 14550375368165, N0 := 74777451602704911499111251115644779035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (467, 1), (16416997, 1), (176091073, 1), (328123560100481, 1)], hprime := hprime_10878, heq := rfl },
  { C := 3380195, D := 1824768, P := 1843796186741, Q := 1707721666560, lo := 5943255, hi := 11886506, k := 1048649721665, N0 := 38842699767763825677902315938517817535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (17689951, 1), (5356074268555642697123627, 1)], hprime := hprime_10879, heq := rfl },
  { C := 3380195, D := 1824768, P := 193454249161, Q := 179177349120, lo := 594330, hi := 1188657, k := 1100255241925, N0 := 427603043176926906959966216771164475, pe := [(5, 2), (7, 1), (195599, 1), (51802669, 1), (241148170976135753287, 1)], hprime := hprime_10880, heq := rfl },
  { C := 3380195, D := 1824768, P := 2558171353537, Q := 2369378618880, lo := 594352, hi := 1188700, k := 14548863839965, N0 := 74772775829344473851109475871696851235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (3389629, 1), (33336601651, 1), (139288903279003, 1)], hprime := hprime_10881, heq := rfl },
  { C := 3380195, D := 1824768, P := 2558071373807, Q := 2369286017280, lo := 594406, hi := 1188808, k := 14546974429715, N0 := 74766931318224637125056938865327189485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (235838189, 1), (13146439847998644111725051, 1)], hprime := hprime_10882, heq := rfl },
  { C := 3380195, D := 1824768, P := 2557991390023, Q := 2369211936000, lo := 594449, hi := 1188894, k := 14545462901515, N0 := 74762255873793336011374654899083658485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (43, 1), (53, 1), (61, 1), (311, 1), (872621, 1), (256189820720881876459, 1)], hprime := hprime_10883, heq := rfl },
  { C := 3380195, D := 1824768, P := 2557951398131, Q := 2369174895360, lo := 594470, hi := 1188938, k := 14544707137415, N0 := 74759918206399208210253428128912625785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (16062910601382023789345617905763, 1)], hprime := hprime_10884, heq := rfl },
  { C := 3380195, D := 1824768, P := 2557891410293, Q := 2369119334400, lo := 594503, hi := 1189002, k := 14543573491265, N0 := 74756411773834919953221481989844492735, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (103140975097, 1), (733071088316663427557, 1)], hprime := hprime_10885, heq := rfl },
  { C := 3380195, D := 1824768, P := 2557871414347, Q := 2369100814080, lo := 594513, hi := 1189024, k := 14543195609215, N0 := 74755242981253998119450805014472025985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (701, 1), (24121, 1), (28948639, 1), (1142034277, 1), (5545411453, 1)], hprime := hprime_10886, heq := rfl },
  { C := 3380195, D := 1824768, P := 2557511487319, Q := 2368767448320, lo := 594708, hi := 1189413, k := 14536393732315, N0 := 74734206277210803649596203026863509285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (152671, 1), (84228403181767867431328169, 1)], hprime := hprime_10887, heq := rfl },
  { C := 3380195, D := 1824768, P := 2557151560291, Q := 2368434082560, lo := 594903, hi := 1189802, k := 14529591855415, N0 := 74713172533529837988617022538594563785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (13121, 1), (9847363, 1), (23978556156408094042033, 1)], hprime := hprime_10888, heq := rfl },
  { C := 3380195, D := 1824768, P := 2557111568399, Q := 2368397041920, lo := 594924, hi := 1189846, k := 14528836091315, N0 := 74710835633637028767574608749733790285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1852088991439, 1), (1672763245140457792081, 1)], hprime := hprime_10889, heq := rfl },
  { C := 3380195, D := 1824768, P := 2557051580561, Q := 2368341480960, lo := 594957, hi := 1189911, k := 14527702445165, N0 := 74707330352324718380660882082631046035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1663, 1), (1087147446857819, 1), (1713543964158797, 1)], hprime := hprime_10890, heq := rfl },
  { C := 3380195, D := 1824768, P := 2556911608939, Q := 2368211838720, lo := 595033, hi := 1190062, k := 14525057270815, N0 := 74699151682388210219561691934937250785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3097621881915331130813256974287259, 1)], hprime := hprime_10891, heq := rfl },
  { C := 3380195, D := 1824768, P := 2556811629209, Q := 2368119237120, lo := 595087, hi := 1190170, k := 14523167860565, N0 := 74693310049398318168804703608481061035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (347, 1), (353, 1), (7903747721, 1), (3199316381087814419, 1)], hprime := hprime_10892, heq := rfl },
  { C := 3380195, D := 1824768, P := 1843716202957, Q := 1707647585280, lo := 5951575, hi := 11903148, k := 1047138193465, N0 := 38839329843075429278280913181025185735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (109, 1), (65287, 1), (67157, 1), (1417712519, 1), (182855672177, 1)], hprime := hprime_10893, heq := rfl },
  { C := 3380195, D := 1824768, P := 2556611669749, Q := 2367934033920, lo := 595195, hi := 1190387, k := 14519389040065, N0 := 74681627468687568513789667117452841535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (279731, 1), (4514100624601, 1), (21703822558703, 1)], hprime := hprime_10894, heq := rfl },
  { C := 3380195, D := 1824768, P := 2556571677857, Q := 2367896993280, lo := 595217, hi := 1190430, k := 14518633275965, N0 := 74679291062188464094226490245148663235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (120391, 1), (122327, 1), (23230906903, 1), (1293100765937, 1)], hprime := hprime_10895, heq := rfl },
  { C := 3380195, D := 1824768, P := 2556271738667, Q := 2367619188480, lo := 595379, hi := 1190756, k := 14512965045215, N0 := 74661769178402539506550861978070397985, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (491, 1), (2203, 1), (66565096447843165366107401, 1)], hprime := hprime_10896, heq := rfl },
  { C := 3380195, D := 1824768, P := 2556151762991, Q := 2367508066560, lo := 595444, hi := 1190886, k := 14510697752915, N0 := 74654761000514158606539720407221786285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (5330713, 1), (1360056865146765915799909, 1)], hprime := hprime_10897, heq := rfl },
  { C := 3380195, D := 1824768, P := 2556071779207, Q := 2367433985280, lo := 595488, hi := 1190973, k := 14509186224715, N0 := 74650089064660313858932010069825154485, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (298060108568219, 1), (195958153758191777, 1)], hprime := hprime_10898, heq := rfl },
  { C := 3380195, D := 1824768, P := 2556011791369, Q := 2367378424320, lo := 595520, hi := 1191038, k := 14508052578565, N0 := 74646585208707595120736078939441463035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (149, 1), (1196939, 1), (2479512789015023317395017, 1)], hprime := hprime_10899, heq := rfl },
  { C := 3380195, D := 1824768, P := 2555971799477, Q := 2367341383680, lo := 595542, hi := 1191081, k := 14507296814465, N0 := 74644249350423718258372054196644612735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (238103476452331674375578730750553, 1)], hprime := hprime_10900, heq := rfl },
  { C := 3380195, D := 1824768, P := 2555891815693, Q := 2367267302400, lo := 595585, hi := 1191168, k := 14505785286265, N0 := 74639577743499010045083835136952377735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (10446545325631, 1), (9557570733067122749, 1)], hprime := hprime_10901, heq := rfl },
  { C := 3380195, D := 1824768, P := 2555851823801, Q := 2367230261760, lo := 595607, hi := 1191211, k := 14505029522165, N0 := 74637241994858178694159640820056993035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5540139223, 1), (558660078477597531980383, 1)], hprime := hprime_10902, heq := rfl },
  { C := 3380195, D := 1824768, P := 2555651864341, Q := 2367045058560, lo := 595716, hi := 1191428, k := 14501250701665, N0 := 74625563799869249496737821365087397535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (1579, 1), (7100477, 1), (1918723993, 1), (2147056114033, 1)], hprime := hprime_10903, heq := rfl },
  { C := 3380195, D := 1824768, P := 2555611872449, Q := 2367008017920, lo := 595737, hi := 1191472, k := 14500494937565, N0 := 74623228270514509168693287899994944035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (367, 1), (12938747, 1), (83569237, 1), (15817401017501, 1)], hprime := hprime_10904, heq := rfl },
  { C := 3380195, D := 1824768, P := 2555371921097, Q := 2366785774080, lo := 595868, hi := 1191733, k := 14495960352965, N0 := 74609215861887385780504900090750482235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (83, 1), (249232843, 1), (7871694748363025430899, 1)], hprime := hprime_10905, heq := rfl },
  { C := 3380195, D := 1824768, P := 2555351925151, Q := 2366767253760, lo := 595879, hi := 1191754, k := 14495582470915, N0 := 74608048220558441816852442587343404285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227371, 1), (13607029949545157498867456429, 1)], hprime := hprime_10906, heq := rfl },
  { C := 3380195, D := 1824768, P := 2555191957583, Q := 2366619091200, lo := 595966, hi := 1191928, k := 14492559414515, N0 := 74598707418856026641952273837791177485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (467, 1), (286547, 1), (1778230018539693505572547, 1)], hprime := hprime_10907, heq := rfl },
  { C := 3380195, D := 1824768, P := 2554991998123, Q := 2366433888000, lo := 596075, hi := 1192146, k := 14488780594015, N0 := 74587032239050849009125791095111885985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (9059, 1), (10076623, 1), (1783311416695887420733, 1)], hprime := hprime_10908, heq := rfl },
  { C := 3380195, D := 1824768, P := 2554712054879, Q := 2366174603520, lo := 596227, hi := 1192451, k := 14483490245315, N0 := 74570688522326237483326341217981396285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (15077, 1), (7072418541057303833493612223, 1)], hprime := hprime_10909, heq := rfl },
  { C := 3380195, D := 1824768, P := 2554652067041, Q := 2366119042560, lo := 596260, hi := 1192516, k := 14482356599165, N0 := 74567186530305292439607527327922620035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (107, 1), (197, 1), (4649, 1), (5443, 1), (256517, 1), (681977, 1), (1068968807, 1)], hprime := hprime_10910, heq := rfl },
  { C := 3380195, D := 1824768, P := 2554592079203, Q := 2366063481600, lo := 596292, hi := 1192582, k := 14481222953015, N0 := 74563684620516631529468586257289942985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (3583, 1), (50762659263516051094917649949, 1)], hprime := hprime_10911, heq := rfl },
  { C := 3380195, D := 1824768, P := 2554512095419, Q := 2365989400320, lo := 596336, hi := 1192669, k := 14479711424815, N0 := 74559015535381970079296466993331416785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (416769349, 1), (1237333196881, 1), (5995569784511, 1)], hprime := hprime_10912, heq := rfl },
  { C := 3380195, D := 1824768, P := 2554472103527, Q := 2365952359680, lo := 596358, hi := 1192712, k := 14478955660715, N0 := 74556681047636162109930322574302886485, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (499, 1), (28679148600577, 1), (4408962658694557, 1)], hprime := hprime_10913, heq := rfl },
  { C := 3380195, D := 1824768, P := 2554352127851, Q := 2365841237760, lo := 596423, hi := 1192843, k := 14476688368415, N0 := 74549677803684829224711550169020226785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (3011, 1), (152363, 1), (59633430063456674375051, 1)], hprime := hprime_10914, heq := rfl },
  { C := 3380195, D := 1824768, P := 2554212156229, Q := 2365711595520, lo := 596499, hi := 1192996, k := 14474043194065, N0 := 74541507768138155089499006061066847535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (797, 1), (24703183989640221489059287021, 1)], hprime := hprime_10915, heq := rfl },
  { C := 3380195, D := 1824768, P := 2554172164337, Q := 2365674554880, lo := 596521, hi := 1193039, k := 14473287429965, N0 := 74539173554499960898732437706791981235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (732389107, 1), (4220417650679114501437627, 1)], hprime := hprime_10916, heq := rfl },
  { C := 3380195, D := 1824768, P := 2554152168391, Q := 2365656034560, lo := 596532, hi := 1193061, k := 14472909547915, N0 := 74538006461386244492279132332892231285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (83, 1), (2864633473003114497599801550721, 1)], hprime := hprime_10917, heq := rfl },
  { C := 3380195, D := 1824768, P := 2554052188661, Q := 2365563432960, lo := 596587, hi := 1193170, k := 14471020137665, N0 := 74532171132871469349312393495770313535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1033, 1), (52859, 1), (8086101750099502128929921, 1)], hprime := hprime_10918, heq := rfl },
  { C := 3380195, D := 1824768, P := 2553912217039, Q := 2365433790720, lo := 596663, hi := 1193323, k := 14468374963315, N0 := 74524002056701443439198365614454758285, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (1667, 1), (15578525218618931196282873683, 1)], hprime := hprime_10919, heq := rfl },
  { C := 3380195, D := 1824768, P := 76780349573, Q := 71113968640, lo := 596725, hi := 1193446, k := 434929644305, N0 := 67357259321372877910367322367610095, pe := [(5, 1), (13, 1), (23, 1), (41, 1), (211, 1), (5208071085127736922200679131, 1)], hprime := hprime_10920, heq := rfl },
  { C := 3380195, D := 1824768, P := 2553672265687, Q := 2365211546880, lo := 596794, hi := 1193585, k := 14463840378715, N0 := 74509998967733188523395564006834872485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (347, 1), (7001, 1), (1271855401297515311496433037, 1)], hprime := hprime_10921, heq := rfl },
  { C := 3380195, D := 1824768, P := 2553612277849, Q := 2365155985920, lo := 596827, hi := 1193650, k := 14462706732565, N0 := 74506498401071835128394545653495149035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (907, 1), (34841, 1), (97770759386360670633429907, 1)], hprime := hprime_10922, heq := rfl },
  { C := 3380195, D := 1824768, P := 2553312338659, Q := 2364878181120, lo := 596991, hi := 1193978, k := 14457038501815, N0 := 74488996801249330157087546178188019785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (157, 1), (821, 1), (144967, 1), (74163743, 1), (71901767085077, 1)], hprime := hprime_10923, heq := rfl },
  { C := 3380195, D := 1824768, P := 2553192362983, Q := 2364767059200, lo := 597056, hi := 1194109, k := 14454771209515, N0 := 74481996736946317103623856124047862485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (349949, 1), (15845432311964664170153423, 1)], hprime := hprime_10924, heq := rfl },
  { C := 3380195, D := 1824768, P := 2553092383253, Q := 2364674457600, lo := 597111, hi := 1194219, k := 14452881799265, N0 := 74476163601292452189453725804955256735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (23186381, 1), (7010410709247765137536451, 1)], hprime := hprime_10925, heq := rfl },
  { C := 3380195, D := 1824768, P := 2552972407577, Q := 2364563335680, lo := 597176, hi := 1194350, k := 14450614506965, N0 := 74469164140026189448909103093273160235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (41, 1), (53, 1), (67, 1), (439, 1), (677, 1), (130430562350033101339901, 1)], hprime := hprime_10926, heq := rfl },
  { C := 3380195, D := 1824768, P := 2552772448117, Q := 2364378132480, lo := 597286, hi := 1194569, k := 14446835686465, N0 := 74457499102202721624266934746479436735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (170239, 1), (112327447, 1), (161464194693573979133, 1)], hprime := hprime_10927, heq := rfl },
  { C := 3380195, D := 1824768, P := 2552612480549, Q := 2364229969920, lo := 597373, hi := 1194744, k := 14443812630065, N0 := 74448167729802220433192182624453251535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (10499857, 1), (73731720211, 1), (36584952768163, 1)], hprime := hprime_10928, heq := rfl },
  { C := 3380195, D := 1824768, P := 2552072590007, Q := 2363729921280, lo := 597669, hi := 1195335, k := 14433609814715, N0 := 74416678665145445926258217232485084485, pe := [(5, 1), (7, 1), (13, 3), (31, 1), (53, 1), (109, 1), (298918609793, 1), (18078199156461173, 1)], hprime := hprime_10929, heq := rfl },
  { C := 3380195, D := 1824768, P := 2552012602169, Q := 2363674360320, lo := 597702, hi := 1195401, k := 14432476168565, N0 := 74413180291345002760053807397174673035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (367, 1), (128530533647, 1), (65416939909901892041, 1)], hprime := hprime_10930, heq := rfl },
  { C := 3380195, D := 1824768, P := 2551992606223, Q := 2363655840000, lo := 597713, hi := 1195423, k := 14432098286515, N0 := 74412014185018695956558975856388113485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (58633584487, 1), (52627089081042125485097, 1)], hprime := hprime_10931, heq := rfl },
  { C := 3380195, D := 1824768, P := 2551952614331, Q := 2363618799360, lo := 597735, hi := 1195467, k := 14431342522415, N0 := 74409681999776843727429270381290360785, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (89, 1), (487, 1), (107377, 1), (30647455009, 1), (162654428177, 1)], hprime := hprime_10932, heq := rfl },
  { C := 3380195, D := 1824768, P := 2551872630547, Q := 2363544718080, lo := 597779, hi := 1195555, k := 14429830994215, N0 := 74405017738936184780609689856996320985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (6277, 1), (28914381594335195340154511671, 1)], hprime := hprime_10933, heq := rfl },
  { C := 3380195, D := 1824768, P := 2551652675141, Q := 2363340994560, lo := 597900, hi := 1195796, k := 14425674291665, N0 := 74392191775420310568004677593260287535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (11136797396862702943103507126017, 1)], hprime := hprime_10934, heq := rfl },
  { C := 3380195, D := 1824768, P := 2551572691357, Q := 2363266913280, lo := 597944, hi := 1195884, k := 14424162763465, N0 := 74387528062794879178384249198473575735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (53, 1), (7058808888454006776110869323097, 1)], hprime := hprime_10935, heq := rfl },
  { C := 3380195, D := 1824768, P := 2551452715681, Q := 2363155791360, lo := 598009, hi := 1196016, k := 14421895471165, N0 := 74380532767964345872553182671047172035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (99497077535684985081635954961839, 1)], hprime := hprime_10936, heq := rfl },
  { C := 3380195, D := 1824768, P := 2551412723789, Q := 2363118750720, lo := 598031, hi := 1196060, k := 14421139707065, N0 := 74378201076116198444902714112506014535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (641, 1), (4811720301229269555358131141149, 1)], hprime := hprime_10937, heq := rfl },
  { C := 3380195, D := 1824768, P := 2551392727843, Q := 2363100230400, lo := 598042, hi := 1196082, k := 14420761825015, N0 := 74377035243897505420007458636473118985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (12137413, 1), (58562492101, 1), (619880360611229, 1)], hprime := hprime_10938, heq := rfl },
  { C := 3380195, D := 1824768, P := 2551292748113, Q := 2363007628800, lo := 598097, hi := 1196192, k := 14418872414765, N0 := 74371206219857847184830969288685473235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (55710588606401, 1), (4258302012615889253, 1)], hprime := hprime_10939, heq := rfl },
  { C := 3380195, D := 1824768, P := 2551272752167, Q := 2362989108480, lo := 598108, hi := 1196214, k := 14418494532715, N0 := 74370040442460676915655629025603310485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (307, 1), (12721, 1), (208976377, 1), (61947543982894121, 1)], hprime := hprime_10940, heq := rfl },
  { C := 3380195, D := 1824768, P := 2551212764329, Q := 2362933547520, lo := 598141, hi := 1196279, k := 14417360886565, N0 := 74366543165090688863849523449307555035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3083829283229968437231993508161209, 1)], hprime := hprime_10941, heq := rfl },
  { C := 3380195, D := 1824768, P := 2550972812977, Q := 2362711303680, lo := 598273, hi := 1196543, k := 14412826301965, N0 := 74352554877933577992423829338385525235, pe := [(5, 1), (7, 2), (13, 1), (29, 2), (53, 1), (10398811, 1), (71074043539, 1), (708630572543, 1)], hprime := hprime_10942, heq := rfl },
  { C := 3380195, D := 1824768, P := 2550852837301, Q := 2362600181760, lo := 598339, hi := 1196675, k := 14410559009665, N0 := 74345561227748727358190219199481105535, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (10667678909916042056006178468581, 1)], hprime := hprime_10943, heq := rfl },
  { C := 3380195, D := 1824768, P := 2550812845409, Q := 2362563141120, lo := 598361, hi := 1196719, k := 14409803245565, N0 := 74343230084115807487738902770447276035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1061070837661561, 1), (152917144878946051, 1)], hprime := hprime_10944, heq := rfl },
  { C := 3380195, D := 1824768, P := 2550752857571, Q := 2362507580160, lo := 598394, hi := 1196785, k := 14408669599415, N0 := 74339733437193331126711822143084947785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4495471, 1), (2587581466609, 1), (265011366175981, 1)], hprime := hprime_10945, heq := rfl },
  { C := 3380195, D := 1824768, P := 2550692869733, Q := 2362452019200, lo := 598427, hi := 1196851, k := 14407535953265, N0 := 74336236872503138899264614335148718735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (440367506131353567129318529280227, 1)], hprime := hprime_10946, heq := rfl },
  { C := 3380195, D := 1824768, P := 2550552898111, Q := 2362322376960, lo := 598504, hi := 1197005, k := 14404890778915, N0 := 74328078541351573110253968192176792285, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (954227758669, 1), (65920047795869630939, 1)], hprime := hprime_10947, heq := rfl },
  { C := 3380195, D := 1824768, P := 2550452918381, Q := 2362229775360, lo := 598559, hi := 1197116, k := 14403001368665, N0 := 74322251436065211325274511297664794535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109267, 1), (103352243494757, 1), (272912019511811, 1)], hprime := hprime_10948, heq := rfl },
  { C := 3380195, D := 1824768, P := 2550312946759, Q := 2362100133120, lo := 598636, hi := 1197270, k := 14400356194315, N0 := 74314093872414964116342678136003127285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (99408203798218167137764178547689, 1)], hprime := hprime_10949, heq := rfl },
  { C := 3380195, D := 1824768, P := 2550252958921, Q := 2362044572160, lo := 598669, hi := 1197336, k := 14399222548165, N0 := 74310597910761522201814537670524959035, pe := [(5, 1), (7, 1), (13, 2), (43, 1), (53, 1), (489691, 1), (2434408784387, 1), (4624194074503, 1)], hprime := hprime_10950, heq := rfl },
  { C := 3380195, D := 1824768, P := 2550192971083, Q := 2361989011200, lo := 598702, hi := 1197402, k := 14398088902015, N0 := 74307102031340364420866270024472889985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (167, 1), (3301, 1), (593627, 1), (487903789, 1), (839083903393, 1)], hprime := hprime_10951, heq := rfl },
  { C := 3380195, D := 1824768, P := 2550013007569, Q := 2361822328320, lo := 598802, hi := 1197600, k := 14394687963565, N0 := 74296614886470595879500704002873278035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10322797, 1), (1893930517, 1), (157586979617046641, 1)], hprime := hprime_10952, heq := rfl },
  { C := 3380195, D := 1824768, P := 2549973015677, Q := 2361785287680, lo := 598824, hi := 1197644, k := 14393932199465, N0 := 74294284510338994589128200555149707735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1709, 1), (649793, 1), (25750635683, 1), (107736557026859, 1)], hprime := hprime_10953, heq := rfl },
  { C := 3380195, D := 1824768, P := 2549913027839, Q := 2361729726720, lo := 598857, hi := 1197711, k := 14392798553315, N0 := 74290789014668496098219339399752768285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2237, 1), (7206522469961, 1), (191097926768046787, 1)], hprime := hprime_10954, heq := rfl },
  { C := 3380195, D := 1824768, P := 2549713068379, Q := 2361544523520, lo := 598967, hi := 1197931, k := 14389019732815, N0 := 74279137956333330982155550355395908785, pe := [(5, 1), (7, 2), (13, 1), (53, 2), (449, 1), (18490954844280021039892747721, 1)], hprime := hprime_10955, heq := rfl },
  { C := 3380195, D := 1824768, P := 2549673076487, Q := 2361507482880, lo := 598989, hi := 1197975, k := 14388263968715, N0 := 74276807854309343470382622972426002485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (503, 1), (1549, 1), (208062092087738802865921223, 1)], hprime := hprime_10956, heq := rfl },
  { C := 3380195, D := 1824768, P := 2549553100811, Q := 2361396360960, lo := 599055, hi := 1198108, k := 14385996676415, N0 := 74269817767523471957943501675319214785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (1693, 1), (4582237837729628436483927379, 1)], hprime := hprime_10957, heq := rfl },
  { C := 3380195, D := 1824768, P := 2549413129189, Q := 2361266718720, lo := 599133, hi := 1198262, k := 14383351502065, N0 := 74261663082003169424307217193571019535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8933, 1), (185173607117353, 1), (1861662643404841, 1)], hprime := hprime_10958, heq := rfl },
  { C := 3380195, D := 1824768, P := 2549353141351, Q := 2361211157760, lo := 599166, hi := 1198328, k := 14382217855915, N0 := 74258168353833989513477169019484339285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3079335200241923678767454655587159, 1)], hprime := hprime_10959, heq := rfl },
  { C := 3380195, D := 1824768, P := 2549253161621, Q := 2361118556160, lo := 599221, hi := 1198439, k := 14380328445665, N0 := 74252343989623765514493472772508981535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151667, 1), (20301671924050084925089481927, 1)], hprime := hprime_10960, heq := rfl },
  { C := 3380195, D := 1824768, P := 2549193173783, Q := 2361062995200, lo := 599254, hi := 1198505, k := 14379194799515, N0 := 74248849480740676626543085450225232485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (971, 1), (10195836047729382458727007219, 1)], hprime := hprime_10961, heq := rfl },
  { C := 3380195, D := 1824768, P := 2549113189999, Q := 2360988913920, lo := 599298, hi := 1198594, k := 14377683271315, N0 := 74244190263480111205955704517398610285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (19423, 1), (30553, 1), (1078205265097, 1), (4811755930913, 1)], hprime := hprime_10962, heq := rfl },
  { C := 3380195, D := 1824768, P := 2549073198107, Q := 2360951873280, lo := 599320, hi := 1198638, k := 14376927507215, N0 := 74241860709671351251381929263936031985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (131, 1), (349, 1), (354323, 1), (6130611857799263691937, 1)], hprime := hprime_10963, heq := rfl },
  { C := 3380195, D := 1824768, P := 1843316284037, Q := 1707277178880, lo := 5993542, hi := 11987082, k := 1039580552465, N0 := 38822482412494357508970507911591338735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (24869407, 1), (2814509829673591136923949, 1)], hprime := hprime_10964, heq := rfl },
  { C := 3380195, D := 1824768, P := 2548893234593, Q := 2360785190400, lo := 599420, hi := 1198837, k := 14373526568765, N0 := 74231378169809494190489241130197975235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1779058513, 1), (1730254650596622702339553, 1)], hprime := hprime_10965, heq := rfl },
  { C := 3380195, D := 1824768, P := 2548773258917, Q := 2360674068480, lo := 599486, hi := 1198969, k := 14371259276465, N0 := 74224390221063010151126813138169766735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (255024487, 1), (12069172360616332833655747, 1)], hprime := hprime_10966, heq := rfl },
  { C := 3380195, D := 1824768, P := 2548753262971, Q := 2360655548160, lo := 599497, hi := 1198992, k := 14370881394415, N0 := 74223225594917817752069692347052992785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3077886195103372081777718944518059, 1)], hprime := hprime_10967, heq := rfl },
  { C := 3380195, D := 1824768, P := 2548593295403, Q := 2360507385600, lo := 599586, hi := 1199169, k := 14367858338015, N0 := 74213908914685415093932217295823197985, pe := [(5, 1), (7, 4), (13, 1), (53, 1), (25969, 1), (389579, 1), (886856096273675696423, 1)], hprime := hprime_10968, heq := rfl },
  { C := 3380195, D := 1824768, P := 2548473319727, Q := 2360396263680, lo := 599652, hi := 1199301, k := 14365591045715, N0 := 74206921788261772390368517498055981485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (286414813, 1), (631993706892065026296059, 1)], hprime := hprime_10969, heq := rfl },
  { C := 3380195, D := 1824768, P := 2548353344051, Q := 2360285141760, lo := 599719, hi := 1199434, k := 14363323753415, N0 := 74199934990767266221124308977993161785, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (659, 1), (237301, 1), (27595721015638526384677, 1)], hprime := hprime_10970, heq := rfl },
  { C := 3380195, D := 1824768, P := 2548273360267, Q := 2360211060480, lo := 599763, hi := 1199523, k := 14361812225215, N0 := 74195277308509337960694554007787057985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (367, 1), (148217243, 1), (844207873910701441957, 1)], hprime := hprime_10971, heq := rfl },
  { C := 3380195, D := 1824768, P := 2548213372429, Q := 2360155499520, lo := 599796, hi := 1199589, k := 14360678579065, N0 := 74191784142753556587882089402796262535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (1301, 1), (3413, 1), (1543151704550175990940357, 1)], hprime := hprime_10972, heq := rfl },
  { C := 3380195, D := 1824768, P := 2548173380537, Q := 2360118458880, lo := 599818, hi := 1199634, k := 14359922814965, N0 := 74189455411267637969107042343594676235, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (3187, 1), (14824481237, 1), (715569722706323141, 1)], hprime := hprime_10973, heq := rfl },
  { C := 3380195, D := 1824768, P := 2548053404861, Q := 2360007336960, lo := 599885, hi := 1199767, k := 14357655522665, N0 := 74182469436095973135661562017792848535, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (75029173660858764290681907342149, 1)], hprime := hprime_10974, heq := rfl },
  { C := 3380195, D := 1824768, P := 2547813453509, Q := 2359785093120, lo := 600018, hi := 1200033, k := 14353120938065, N0 := 74168498472540053071729075199302383535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (16537145117203, 1), (185982329528818328503, 1)], hprime := hprime_10975, heq := rfl },
  { C := 3380195, D := 1824768, P := 2547793457563, Q := 2359766572800, lo := 600029, hi := 1200055, k := 14352743056015, N0 := 74167334284967042718431276111791471985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (5354849, 1), (33785414657244703916831483, 1)], hprime := hprime_10976, heq := rfl },
  { C := 3380195, D := 1824768, P := 2547753465671, Q := 2359729532160, lo := 600051, hi := 1200099, k := 14351987291915, N0 := 74165005937231783389695635543245015285, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (43871770820797, 1), (345327025024199849, 1)], hprime := hprime_10977, heq := rfl },
  { C := 3380195, D := 1824768, P := 2547513514319, Q := 2359507288320, lo := 600184, hi := 1200365, k := 14347452707315, N0 := 74151036618321545997360605113276534285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (751, 1), (49330092648782707500506860523, 1)], hprime := hprime_10978, heq := rfl },
  { C := 3380195, D := 1824768, P := 2547393538643, Q := 2359396166400, lo := 600251, hi := 1200499, k := 14345185415015, N0 := 74144052452260132102672326814848888985, pe := [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (151, 1), (5659, 1), (186456936821, 1), (78126238196933, 1)], hprime := hprime_10979, heq := rfl },
  { C := 3380195, D := 1824768, P := 2547313554859, Q := 2359322085120, lo := 600295, hi := 1200587, k := 14343673886815, N0 := 74139396524290932025279858659066234785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (643369, 1), (32071212611943807479503639, 1)], hprime := hprime_10980, heq := rfl },
  { C := 3380195, D := 1824768, P := 2547253567021, Q := 2359266524160, lo := 600328, hi := 1200654, k := 14342540240665, N0 := 74135904674251696789745359164893026535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (148568367973, 1), (20692595712521568901433, 1)], hprime := hprime_10981, heq := rfl },
  { C := 3380195, D := 1824768, P := 2547213575129, Q := 2359229483520, lo := 600351, hi := 1200698, k := 14341784476565, N0 := 74133576819910142262488955512903165035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (839, 1), (606785989, 1), (3528792143, 1), (55200423763, 1)], hprime := hprime_10982, heq := rfl },
  { C := 3380195, D := 1824768, P := 2547013615669, Q := 2359044280320, lo := 600462, hi := 1200921, k := 14338005656065, N0 := 74121938096417597183406089382461185535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (61, 1), (1249, 1), (23473, 1), (412827631, 1), (219117099136973, 1)], hprime := hprime_10983, heq := rfl },
  { C := 3380195, D := 1824768, P := 2546953627831, Q := 2358988719360, lo := 600495, hi := 1200987, k := 14336872009915, N0 := 74118446657539782615770953985418473285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (661, 1), (3373, 1), (8527, 1), (4844327, 1), (33372714107520607, 1)], hprime := hprime_10984, heq := rfl },
  { C := 3380195, D := 1824768, P := 2546893639993, Q := 2358933158400, lo := 600528, hi := 1201054, k := 14335738363765, N0 := 74114955300894252181715691407801860235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3073396446232396938905896388463689, 1)], hprime := hprime_10985, heq := rfl },
  { C := 3380195, D := 1824768, P := 2546793660263, Q := 2358840556800, lo := 600584, hi := 1201165, k := 14333848953515, N0 := 74109136555890110644023304488276614485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (604549063, 1), (5083384199559042644647153, 1)], hprime := hprime_10986, heq := rfl },
  { C := 3380195, D := 1824768, P := 2546773664317, Q := 2358822036480, lo := 600595, hi := 1201187, k := 14333471071465, N0 := 74107972834300043714344784710846931735, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (89, 1), (197, 1), (233586542327, 1), (6305603449863041, 1)], hprime := hprime_10987, heq := rfl },
  { C := 3380195, D := 1824768, P := 2546613696749, Q := 2358673873920, lo := 600684, hi := 1201365, k := 14330448015065, N0 := 74098663390508644811236117769113866535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (89, 1), (431, 1), (479, 1), (12864027664126307411518313, 1)], hprime := hprime_10988, heq := rfl },
  { C := 3380195, D := 1824768, P := 2546473725127, Q := 2358544231680, lo := 600762, hi := 1201521, k := 14327802840715, N0 := 74090518106879494883565292308416346485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3072383085501948782233684109824439, 1)], hprime := hprime_10989, heq := rfl },
  { C := 3380195, D := 1824768, P := 2546113798099, Q := 2358210865920, lo := 600962, hi := 1201922, k := 14321000963815, N0 := 74069575147640212694765704466560917785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (599, 1), (1106233, 1), (2776727, 1), (59184077, 1), (101826619, 1)], hprime := hprime_10990, heq := rfl },
  { C := 3380195, D := 1824768, P := 2546073806207, Q := 2358173825280, lo := 600985, hi := 1201966, k := 14320245199715, N0 := 74067248334907590526187689860634979485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (4025449718727492719392996471453, 1)], hprime := hprime_10991, heq := rfl },
  { C := 3380195, D := 1824768, P := 2545953830531, Q := 2358062703360, lo := 601051, hi := 1202100, k := 14317977907415, N0 := 74060268115995815043333306894660095785, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (3332578913, 1), (21431329631406292483001, 1)], hprime := hprime_10992, heq := rfl },
  { C := 3380195, D := 1824768, P := 2545753871071, Q := 2357877500160, lo := 601163, hi := 1202323, k := 14314199086915, N0 := 74048635148763159314841538124045060285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (8387, 1), (7030265421293, 1), (105634190319293, 1)], hprime := hprime_10993, heq := rfl },
  { C := 3380195, D := 1824768, P := 2545713879179, Q := 2357840459520, lo := 601185, hi := 1202367, k := 14313443322815, N0 := 74046308664959673680583014795823518785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (58093336456277, 1), (52855456359933858767, 1)], hprime := hprime_10994, heq := rfl },
  { C := 3380195, D := 1824768, P := 1843136320523, Q := 1707110496000, lo := 6012627, hi := 12025251, k := 1036179614015, N0 := 38814902261100995149688981422024545985, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (70853, 1), (76091, 1), (3482030239, 1), (1749810736963, 1)], hprime := hprime_10995, heq := rfl },
  { C := 3380195, D := 1824768, P := 2545413939989, Q := 2357562654720, lo := 601353, hi := 1202702, k := 14307775092065, N0 := 74028861201390889982692288109365029535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (83, 1), (2175638766152878959318405593719, 1)], hprime := hprime_10996, heq := rfl },
  { C := 3380195, D := 1824768, P := 2545054012961, Q := 2357229288960, lo := 601553, hi := 1203104, k := 14300973215165, N0 := 74007926958773725953359219126676116035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (236073707583131233204227241667893, 1)], hprime := hprime_10997, heq := rfl },
  { C := 3380195, D := 1824768, P := 2544854053501, Q := 2357044085760, lo := 601665, hi := 1203327, k := 14297194394665, N0 := 73996298103155276903861091327366040535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (240788328943399, 1), (439429588614355879, 1)], hprime := hprime_10998, heq := rfl },
  { C := 3380195, D := 1824768, P := 2544674089987, Q := 2356877402880, lo := 601766, hi := 1203529, k := 14293793456215, N0 := 73985832914305372028321568092534914985, pe := [(5, 1), (7, 3), (13, 1), (23, 1), (53, 1), (367, 1), (379, 1), (26586839, 1), (113565289, 1), (6482160719, 1)], hprime := hprime_10999, heq := rfl },
  { C := 3380195, D := 1824768, P := 2544394146743, Q := 2356618118400, lo := 601922, hi := 1203842, k := 14288503107515, N0 := 73969555202694158389300034608086716485, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (25776193276507407046174069491281, 1)], hprime := hprime_11000, heq := rfl },
  { C := 3380195, D := 1824768, P := 2544374150797, Q := 2356599598080, lo := 601934, hi := 1203864, k := 14288125225465, N0 := 73968392577534546574019819089671689735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (719, 1), (20129, 1), (1403559658996640405496389, 1)], hprime := hprime_11001, heq := rfl },
  { C := 3380195, D := 1824768, P := 135205108163, Q := 125226984960, lo := 601980, hi := 1203957, k := 759195946775, N0 := 208867289709358136984829707497582825, pe := [(5, 2), (7, 1), (23, 1), (2267, 1), (22890381269399527871932940899, 1)], hprime := hprime_11002, heq := rfl },
  { C := 3380195, D := 1824768, P := 2544094207553, Q := 2356340313600, lo := 602090, hi := 1204178, k := 14282834876765, N0 := 73952116784676629385195318058499139235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (167, 1), (4062889, 1), (30333718101999542437747, 1)], hprime := hprime_11003, heq := rfl },
  { C := 3380195, D := 1824768, P := 2543954235931, Q := 2356210671360, lo := 602169, hi := 1204334, k := 14280189702415, N0 := 73943979559811324548352028901559340785, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (61, 1), (107, 1), (11458244477965760963220987437, 1)], hprime := hprime_11004, heq := rfl },
  { C := 3380195, D := 1824768, P := 2543854256201, Q := 2356118069760, lo := 602225, hi := 1204446, k := 14278300292165, N0 := 73938167530443720586349255568498863035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (701, 1), (230799011, 1), (18950883211021076403919, 1)], hprime := hprime_11005, heq := rfl },
  { C := 3380195, D := 1824768, P := 2543614304849, Q := 2355895825920, lo := 602359, hi := 1204715, k := 14273765707565, N0 := 73924219591927357924781158189316174035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3065487024338683720704174090371809, 1)], hprime := hprime_11006, heq := rfl },
  { C := 3380195, D := 1824768, P := 2543554317011, Q := 2355840264960, lo := 602393, hi := 1204783, k := 14272632061415, N0 := 73920732812878977593338815893085749785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (491, 1), (626598421, 1), (1423344963912239225267, 1)], hprime := hprime_11007, heq := rfl },
  { C := 3380195, D := 1824768, P := 2543374353497, Q := 2355673582080, lo := 602494, hi := 1204985, k := 14269231122965, N0 := 73910272969127541400491025920951072235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (43, 1), (53, 1), (1447, 1), (471659, 1), (2489749, 1), (2467447604993947, 1)], hprime := hprime_11008, heq := rfl },
  { C := 3380195, D := 1824768, P := 2543314365659, Q := 2355618021120, lo := 602527, hi := 1205052, k := 14268097476815, N0 := 73906786519008297603368174902425044785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8293, 1), (369560365400176735657858802863, 1)], hprime := hprime_11009, heq := rfl },
  { C := 3380195, D := 1824768, P := 193361674031, Q := 179091601920, lo := 602535, hi := 1205067, k := 1084753493075, N0 := 427193883050677132008355224248337325, pe := [(5, 2), (7, 1), (59, 1), (6911, 1), (663054512669, 1), (9029107775448179, 1)], hprime := hprime_11010, heq := rfl },
  { C := 3380195, D := 1824768, P := 2543254377821, Q := 2355562460160, lo := 602561, hi := 1205119, k := 14266963830665, N0 := 73903300151121337939825196703325116535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (325541, 1), (9413928008080944474496607849, 1)], hprime := hprime_11011, heq := rfl },
  { C := 3380195, D := 1824768, P := 2543174394037, Q := 2355488378880, lo := 602606, hi := 1205209, k := 14265452302465, N0 := 73898651788522278151781027934743588735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (3282571, 1), (70337153, 1), (58468840003425989, 1)], hprime := hprime_11012, heq := rfl },
  { C := 3380195, D := 1824768, P := 1842996348901, Q := 1706980853760, lo := 6027558, hi := 12055113, k := 1033534439665, N0 := 38809007099462592368078113917679435535, pe := [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (701, 1), (55021, 1), (484867, 1), (299843227772180801, 1)], hprime := hprime_11013, heq := rfl },
  { C := 3380195, D := 1824768, P := 2542774475117, Q := 2355117972480, lo := 602831, hi := 1205658, k := 14257894661465, N0 := 73875412168387889440356792609865261735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (23789, 1), (298621, 1), (13910874259949187624251, 1)], hprime := hprime_11014, heq := rfl },
  { C := 3380195, D := 1824768, P := 2542474535927, Q := 2354840167680, lo := 602999, hi := 1205995, k := 14252226430715, N0 := 73857984851728718469534906682801076485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (743, 1), (368809168339, 1), (11176856250498178907, 1)], hprime := hprime_11015, heq := rfl },
  { C := 3380195, D := 1824768, P := 2542394552143, Q := 2354766086400, lo := 603044, hi := 1206085, k := 14250714902515, N0 := 73853337914489250330208533450938601485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1483, 1), (85667, 1), (24106166558484508757369599, 1)], hprime := hprime_11016, heq := rfl },
  { C := 3380195, D := 1824768, P := 2542294572413, Q := 2354673484800, lo := 603100, hi := 1206198, k := 14248825492265, N0 := 73847529448520625490000248959675755735, pe := [(5, 1), (7, 2), (13, 1), (53, 2), (337, 1), (5221927, 1), (4690445538049568026841, 1)], hprime := hprime_11017, heq := rfl },
  { C := 3380195, D := 1824768, P := 2542274576467, Q := 2354654964480, lo := 603112, hi := 1206220, k := 14248447610215, N0 := 73846367782737661899818549667898552985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (105595126488360602429191374188191, 1)], hprime := hprime_11018, heq := rfl },
  { C := 3380195, D := 1824768, P := 1842956357009, Q := 1706943813120, lo := 6031838, hi := 12063673, k := 1032778675565, N0 := 38807322849798189992626310307292646035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1237419857, 1), (1300496945509757552310737, 1)], hprime := hprime_11019, heq := rfl },
  { C := 3380195, D := 1824768, P := 2542054621061, Q := 2354451240960, lo := 603235, hi := 1206468, k := 14244290907665, N0 := 73833590062161812720738924800807383535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (911, 1), (26869247, 1), (224562715782003353561, 1)], hprime := hprime_11020, heq := rfl },
  { C := 3380195, D := 1824768, P := 2541974637277, Q := 2354377159680, lo := 603281, hi := 1206558, k := 14242779379465, N0 := 73828943892423663161491364550255167735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (9972430406747211301100166013727, 1)], hprime := hprime_11021, heq := rfl },
  { C := 3380195, D := 1824768, P := 2541614710249, Q := 2354043793920, lo := 603483, hi := 1206964, k := 14235977502565, N0 := 73808037937712241083634545450144379035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (1787, 1), (48021101, 1), (89839892146468281731, 1)], hprime := hprime_11022, heq := rfl },
  { C := 3380195, D := 1824768, P := 2541574718357, Q := 2354006753280, lo := 603506, hi := 1207009, k := 14235221738465, N0 := 73805715236593825594050171815523400735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (108877, 1), (14871803, 1), (28211628390831875657, 1)], hprime := hprime_11023, heq := rfl },
  { C := 3380195, D := 1824768, P := 2541554722411, Q := 2353988232960, lo := 603517, hi := 1207031, k := 14234843856415, N0 := 73804553899739998538187963801450594785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (49843457, 1), (9557805527, 1), (6424355238505181, 1)], hprime := hprime_11024, heq := rfl },
  { C := 3380195, D := 1824768, P := 2541454742681, Q := 2353895631360, lo := 603573, hi := 1207144, k := 14232954446165, N0 := 73798747352524670148176711763463397035, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (191, 1), (8006333, 1), (12429934249189783358723, 1)], hprime := hprime_11025, heq := rfl },
  { C := 3380195, D := 1824768, P := 2541274779167, Q := 2353728948480, lo := 603675, hi := 1207347, k := 14229553507715, N0 := 73788296143163067981215567831069135485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (1187, 1), (28964063453207791197863417773, 1)], hprime := hprime_11026, heq := rfl },
  { C := 3380195, D := 1824768, P := 2541094815653, Q := 2353562265600, lo := 603777, hi := 1207550, k := 14226152569265, N0 := 73777845673892023016473279273509766735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (1949, 1), (23417, 1), (443934258577110383575783, 1)], hprime := hprime_11027, heq := rfl },
  { C := 3380195, D := 1824768, P := 2540954844031, Q := 2353432623360, lo := 603856, hi := 1207708, k := 14223507394915, N0 := 73769718042793200430615152382948208285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10428013739296723, 1), (293352141244793333, 1)], hprime := hprime_11028, heq := rfl },
  { C := 3380195, D := 1824768, P := 2540894856193, Q := 2353377062400, lo := 603889, hi := 1207776, k := 14222373748765, N0 := 73766234909376083354547171747941515235, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (4822889, 1), (349516560073, 1), (19941321465907, 1)], hprime := hprime_11029, heq := rfl },
  { C := 3380195, D := 1824768, P := 2540674900787, Q := 2353173338880, lo := 604014, hi := 1208024, k := 14218217046215, N0 := 73753464123722862774036821319118044985, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (229, 1), (587, 1), (25163, 1), (25469, 1), (204923, 1), (2023547, 1), (2088139, 1)], hprime := hprime_11030, heq := rfl },
  { C := 3380195, D := 1824768, P := 2540314973759, Q := 2352839973120, lo := 604217, hi := 1208431, k := 14211415169315, N0 := 73732568859208378061563468744400152285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (179855274015949014066332813953727, 1)], hprime := hprime_11031, heq := rfl },
  { C := 3380195, D := 1824768, P := 2540194998083, Q := 2352728851200, lo := 604285, hi := 1208567, k := 14209147877015, N0 := 73725604428895156226044667108236314985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (6317, 1), (8963, 1), (855228893773, 1), (9019581707119, 1)], hprime := hprime_11032, heq := rfl },
  { C := 3380195, D := 1824768, P := 2540015034569, Q := 2352562168320, lo := 604387, hi := 1208771, k := 14205746938565, N0 := 73715158400167454474615510799686303035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (14382127, 1), (11127035159, 1), (19101477316849313, 1)], hprime := hprime_11033, heq := rfl },
  { C := 3380195, D := 1824768, P := 2539955046731, Q := 2352506607360, lo := 604421, hi := 1208839, k := 14204613292415, N0 := 73711676555056122157965537669021830785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (105402527479757372586765338026871, 1)], hprime := hprime_11034, heq := rfl },
  { C := 3380195, D := 1824768, P := 2539895058893, Q := 2352451046400, lo := 604455, hi := 1208907, k := 14203479646265, N0 := 73708194792177073974895437357783457735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (427103, 1), (2234971, 1), (3202019662203773842553, 1)], hprime := hprime_11035, heq := rfl },
  { C := 3380195, D := 1824768, P := 2539875062947, Q := 2352432526080, lo := 604466, hi := 1208929, k := 14203101764215, N0 := 73707034222824565499112042325020910985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9623, 1), (171167, 1), (216588319, 1), (8567539492957541, 1)], hprime := hprime_11036, heq := rfl },
  { C := 3380195, D := 1824768, P := 1842836381333, Q := 1706832691200, lo := 6044715, hi := 12089427, k := 1030511383265, N0 := 38802270320091073889150560327935208735, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (167, 1), (311, 1), (1877, 1), (4219, 1), (32866487, 1), (2245898146529, 1)], hprime := hprime_11037, heq := rfl },
  { C := 3380195, D := 1824768, P := 2539755087271, Q := 2352321404160, lo := 604534, hi := 1209065, k := 14200834471915, N0 := 73700070998584844289431375373773195285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (1716089, 1), (28402987, 1), (189430028083211623, 1)], hprime := hprime_11038, heq := rfl },
  { C := 3380195, D := 1824768, P := 2539695099433, Q := 2352265843200, lo := 604568, hi := 1209133, k := 14199700825765, N0 := 73696589509813409884960851127288486235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (308177923, 1), (162565642625987082386063, 1)], hprime := hprime_11039, heq := rfl },
  { C := 3380195, D := 1824768, P := 2539515135919, Q := 2352099160320, lo := 604670, hi := 1209337, k := 14196299887315, N0 := 73686145536892811473028515304390954285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3055614577519917539831163811088159, 1)], hprime := hprime_11040, heq := rfl },
  { C := 3380195, D := 1824768, P := 2539475144027, Q := 2352062119680, lo := 604693, hi := 1209382, k := 14195544123215, N0 := 73683824754527692433641174123045623985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (631, 1), (4842342851657236204993779747469, 1)], hprime := hprime_11041, heq := rfl },
  { C := 3380195, D := 1824768, P := 2539415156189, Q := 2352006558720, lo := 604727, hi := 1209450, k := 14194410477065, N0 := 73680343649506917319210056367216044535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (143281, 1), (570967, 1), (616601809, 1), (3187912325977, 1)], hprime := hprime_11042, heq := rfl },
  { C := 3380195, D := 1824768, P := 2539355168351, Q := 2351950997760, lo := 604761, hi := 1209519, k := 14193276830915, N0 := 73676862626718426338358811430812564285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (212304769, 1), (2055824644722659949764473, 1)], hprime := hprime_11043, heq := rfl },
  { C := 3380195, D := 1824768, P := 2539175204837, Q := 2351784314880, lo := 604863, hi := 1209723, k := 14189875892465, N0 := 73666420051746658197284313538158718735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1787, 1), (4999, 1), (341959449726835906473860153, 1)], hprime := hprime_11044, heq := rfl },
  { C := 3380195, D := 1824768, P := 2538995241323, Q := 2351617632000, lo := 604965, hi := 1209927, k := 14186474954015, N0 := 73655978216865447258428671020339765985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (307, 1), (282232770683, 1), (323406260533665191, 1)], hprime := hprime_11045, heq := rfl },
  { C := 3380195, D := 1824768, P := 2538975245377, Q := 2351599111680, lo := 604976, hi := 1209950, k := 14186097071965, N0 := 73654818058674359450544640084707715235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5639, 1), (6121, 1), (88489027196625629419009231, 1)], hprime := hprime_11046, heq := rfl },
  { C := 3380195, D := 1824768, P := 2538855269701, Q := 2351487989760, lo := 605044, hi := 1210086, k := 14183829779665, N0 := 73647857301403162248260157716242975535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (48590459747917, 1), (62852396501630079977, 1)], hprime := hprime_11047, heq := rfl },
  { C := 3380195, D := 1824768, P := 2538675306187, Q := 2351321306880, lo := 605147, hi := 1210290, k := 14180428841215, N0 := 73637416782238497446682480309241609985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2254938011, 1), (1354180860087010154818849, 1)], hprime := hprime_11048, heq := rfl },
  { C := 3380195, D := 1824768, P := 2538575326457, Q := 2351228705280, lo := 605203, hi := 1210404, k := 14178539430965, N0 := 73631616813605899743061053825342348235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6199429, 1), (15546884504087, 1), (31679769121043, 1)], hprime := hprime_11049, heq := rfl },
  { C := 3380195, D := 1824768, P := 2538555330511, Q := 2351210184960, lo := 605215, hi := 1210427, k := 14178161548915, N0 := 73630456847290141580196726135037862285, pe := [(5, 1), (7, 1), (13, 3), (53, 1), (3187, 1), (40483, 1), (140032477405911661495391, 1)], hprime := hprime_11050, heq := rfl },
  { C := 3380195, D := 1824768, P := 2538495342673, Q := 2351154624000, lo := 605249, hi := 1210495, k := 14177027902765, N0 := 73626977003164389847323658277075137235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (8504626681825120675514743742071, 1)], hprime := hprime_11051, heq := rfl },
  { C := 3380195, D := 1824768, P := 2538275387267, Q := 2350950900480, lo := 605374, hi := 1210745, k := 14172871200215, N0 := 73614218278246175525194654697412882985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (797, 1), (1766159, 1), (6714038014603093363691, 1)], hprime := hprime_11052, heq := rfl },
  { C := 3380195, D := 1824768, P := 2538195403483, Q := 2350876819200, lo := 605419, hi := 1210836, k := 14171359672015, N0 := 73609579016019893186656411278652999985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6047, 1), (504785764781859902302078402837, 1)], hprime := hprime_11053, heq := rfl },
  { C := 3380195, D := 1824768, P := 2538155411591, Q := 2350839778560, lo := 605442, hi := 1210881, k := 14170603907915, N0 := 73607259439728274773107204782223791285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2665133, 1), (1145287432756684280931798323, 1)], hprime := hprime_11054, heq := rfl },
  { C := 3380195, D := 1824768, P := 2538015439969, Q := 2350710136320, lo := 605522, hi := 1211041, k := 14167958733565, N0 := 73599141210520604793214536912712908035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (230693, 1), (3921499, 1), (3373641692532365659687, 1)], hprime := hprime_11055, heq := rfl },
  { C := 3380195, D := 1824768, P := 2537715500779, Q := 2350432331520, lo := 605693, hi := 1211382, k := 14162290502815, N0 := 73581746512667473475742202691334738785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (23827, 1), (1410134653, 1), (1020382188273225301, 1)], hprime := hprime_11056, heq := rfl },
  { C := 3380195, D := 1824768, P := 2537675508887, Q := 2350395290880, lo := 605715, hi := 1211428, k := 14161534738715, N0 := 73579427374948037107952317898511392485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (4099, 1), (106339148656787628593819969323, 1)], hprime := hprime_11057, heq := rfl },
  { C := 3380195, D := 1824768, P := 2537595525103, Q := 2350321209600, lo := 605761, hi := 1211519, k := 14160023210515, N0 := 73574789209152209883812378738766165485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (16817434969, 1), (10671687072975089799943, 1)], hprime := hprime_11058, heq := rfl },
  { C := 3380195, D := 1824768, P := 1842716405657, Q := 1706721569280, lo := 6057650, hi := 12115296, k := 1028244090965, N0 := 38797218119313094319994301626282168235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2221, 1), (1110709, 1), (43915273, 1), (2121538140405991, 1)], hprime := hprime_11059, heq := rfl },
  { C := 3380195, D := 1824768, P := 2537495545373, Q := 2350228608000, lo := 605818, hi := 1211633, k := 14158133800265, N0 := 73568991707488136187587136837649879735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (32732437, 1), (76006431509, 1), (1226249530286933, 1)], hprime := hprime_11060, heq := rfl },
  { C := 3380195, D := 1824768, P := 2537375569697, Q := 2350117486080, lo := 605886, hi := 1211770, k := 14155866507965, N0 := 73562035007009622908576380227539367235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3919, 1), (778379169759362767920347436031, 1)], hprime := hprime_11061, heq := rfl },
  { C := 3380195, D := 1824768, P := 2537355573751, Q := 2350098965760, lo := 605898, hi := 1211792, k := 14155488625915, N0 := 73560875588909092302911204666742209285, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (109, 1), (39097, 1), (5518637183, 1), (3016403201977807, 1)], hprime := hprime_11062, heq := rfl },
  { C := 3380195, D := 1824768, P := 2537255594021, Q := 2350006364160, lo := 605955, hi := 1211906, k := 14153599215665, N0 := 73555078635460246163885114895133251535, pe := [(5, 1), (7, 2), (13, 2), (17, 1), (53, 1), (61, 1), (32322522700817825376475797227, 1)], hprime := hprime_11063, heq := rfl },
  { C := 3380195, D := 1824768, P := 2537175610237, Q := 2349932282880, lo := 606000, hi := 1211998, k := 14152087687465, N0 := 73550441237165737519823988716698283735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1381, 1), (27967, 1), (78969330338388312370322807, 1)], hprime := hprime_11064, heq := rfl },
  { C := 3380195, D := 1824768, P := 59783346277, Q := 55371340800, lo := 606029, hi := 1212055, k := 333449084785, N0 := 40836138422675327999983958358147215, pe := [(5, 1), (23, 1), (355096855849350678260730072679541, 1)], hprime := hprime_11065, heq := rfl },
  { C := 3380195, D := 1824768, P := 2537115622399, Q := 2349876721920, lo := 606035, hi := 1212066, k := 14150954041315, N0 := 73546963284382520859287995705535840285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (4793, 1), (17036901790903, 1), (64284060045341, 1)], hprime := hprime_11066, heq := rfl },
  { C := 3380195, D := 1824768, P := 2536995646723, Q := 2349765600000, lo := 606103, hi := 1212203, k := 14148686749015, N0 := 73540007625512939938955628141489250985, pe := [(5, 1), (7, 1), (13, 2), (53, 2), (521, 1), (8495314457738833764883456331, 1)], hprime := hprime_11067, heq := rfl },
  { C := 3380195, D := 1824768, P := 2536895666993, Q := 2349672998400, lo := 606160, hi := 1212317, k := 14146797338765, N0 := 73534211494386935135728266564141285235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (821, 1), (2325195407, 1), (23841015899044250161, 1)], hprime := hprime_11068, heq := rfl },
  { C := 3380195, D := 1824768, P := 2536815683209, Q := 2349598917120, lo := 606206, hi := 1212408, k := 14145285810565, N0 := 73529574753950699560306122941115111035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (9887, 1), (2829330986585911630356488323, 1)], hprime := hprime_11069, heq := rfl },
  { C := 3380195, D := 1824768, P := 2536655715641, Q := 2349450754560, lo := 606297, hi := 1212591, k := 14142262754165, N0 := 73520301711650410455221157398668625035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (208261319143, 1), (14638999618170562512463, 1)], hprime := hprime_11070, heq := rfl },
  { C := 3380195, D := 1824768, P := 2536515744019, Q := 2349321112320, lo := 606377, hi := 1212751, k := 14139617579815, N0 := 73512188279325981600821070662346861785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (1321, 1), (3253, 1), (194677719277, 1), (7802828713177, 1)], hprime := hprime_11071, heq := rfl },
  { C := 3380195, D := 1824768, P := 2536295788613, Q := 2349117388800, lo := 606503, hi := 1213002, k := 14135460877265, N0 := 73499439504514147441856678233242610735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12092682961, 1), (252042682996619166009349, 1)], hprime := hprime_11072, heq := rfl },
  { C := 3380195, D := 1824768, P := 2536275792667, Q := 2349098868480, lo := 606514, hi := 1213025, k := 14135082995215, N0 := 73498280579807321637670739589002047985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (911, 1), (2437, 1), (125882333, 1), (13787157606853459, 1)], hprime := hprime_11073, heq := rfl },
  { C := 3380195, D := 1824768, P := 2536095829153, Q := 2348932185600, lo := 606617, hi := 1213231, k := 14131682056765, N0 := 73487850668607310067896655887967479235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (229, 1), (146051, 1), (309371, 1), (3309166767883987189, 1)], hprime := hprime_11074, heq := rfl },
  { C := 3380195, D := 1824768, P := 2535995849423, Q := 2348839584000, lo := 606674, hi := 1213346, k := 14129792646515, N0 := 73482056593288408604166114796271993485, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (347, 1), (719, 1), (14797, 1), (28837, 1), (407331247, 1), (528338857, 1)], hprime := hprime_11075, heq := rfl },
  { C := 3380195, D := 1824768, P := 2535875873747, Q := 2348728462080, lo := 606743, hi := 1213483, k := 14127525354215, N0 := 73475104004424102004148999157466440985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (32497, 1), (133283, 1), (4446300049, 1), (158210807280161, 1)], hprime := hprime_11076, heq := rfl },
  { C := 3380195, D := 1824768, P := 2535855877801, Q := 2348709941760, lo := 606754, hi := 1213506, k := 14127147472165, N0 := 73473945271592605844982763758553443035, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (2969, 1), (63097, 1), (331918229863450168929337, 1)], hprime := hprime_11077, heq := rfl },
  { C := 3380195, D := 1824768, P := 2535815885909, Q := 2348672901120, lo := 606777, hi := 1213552, k := 14126391708065, N0 := 73471627833340374904510250567202813535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (419, 1), (25876888411515365564052502831, 1)], hprime := hprime_11078, heq := rfl },
  { C := 3380195, D := 1824768, P := 2535615926449, Q := 2348487697920, lo := 606892, hi := 1213781, k := 14122612887565, N0 := 73460041190294447759346836739956994035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (4113573281189, 1), (38975443155643606399, 1)], hprime := hprime_11079, heq := rfl },
  { C := 3380195, D := 1824768, P := 2535575934557, Q := 2348450657280, lo := 606915, hi := 1213826, k := 14121857123465, N0 := 73457723971328307841753984400409295735, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (1519984514707, 1), (9872223986535247709, 1)], hprime := hprime_11080, heq := rfl },
  { C := 3380195, D := 1824768, P := 2535555938611, Q := 2348432136960, lo := 606926, hi := 1213849, k := 14121479241415, N0 := 73456565375550618571887537033873129785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (67, 1), (337, 1), (389953, 1), (20350611383534082573121, 1)], hprime := hprime_11081, heq := rfl },
  { C := 3380195, D := 1824768, P := 2535495950773, Q := 2348376576000, lo := 606960, hi := 1213918, k := 14120345595265, N0 := 73453089643039073518008110147215364735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3045950223638360917188808216761989, 1)], hprime := hprime_11082, heq := rfl },
  { C := 3380195, D := 1824768, P := 2535216007529, Q := 2348117291520, lo := 607121, hi := 1214239, k := 14115055246565, N0 := 73436870645278731255015769733001995035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (8513, 1), (387388073, 1), (54318665993276515073, 1)], hprime := hprime_11083, heq := rfl },
  { C := 3380195, D := 1824768, P := 2535156019691, Q := 2348061730560, lo := 607155, hi := 1214308, k := 14113921600415, N0 := 73433395378750129624755622156425458785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (149, 1), (261887, 1), (11148285803477262102050599, 1)], hprime := hprime_11084, heq := rfl },
  { C := 3380195, D := 1824768, P := 2535016048069, Q := 2347932088320, lo := 607236, hi := 1214468, k := 14111276426065, N0 := 73425286743308941895848116553292815535, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (277, 1), (9191770240249, 1), (7427686749274153, 1)], hprime := hprime_11085, heq := rfl },
  { C := 3380195, D := 1824768, P := 2534916068339, Q := 2347839486720, lo := 607293, hi := 1214583, k := 14109387015815, N0 := 73419495134958564439513760044380305785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (247743733, 1), (945318371110030187180371, 1)], hprime := hprime_11086, heq := rfl },
  { C := 3380195, D := 1824768, P := 2534856080501, Q := 2347783925760, lo := 607327, hi := 1214652, k := 14108253369665, N0 := 73416020279591383477152976564934265535, pe := [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (39827, 1), (16848954593, 1), (12567410948385679, 1)], hprime := hprime_11087, heq := rfl },
  { C := 3380195, D := 1824768, P := 2534796092663, Q := 2347728364800, lo := 607362, hi := 1214721, k := 14107119723515, N0 := 73412545506456486648372065904914324485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (16651, 1), (2614793, 1), (362283098371908833261, 1)], hprime := hprime_11088, heq := rfl },
  { C := 3380195, D := 1824768, P := 2534556141311, Q := 2347506120960, lo := 607500, hi := 1214996, k := 14102585138915, N0 := 73398647236239740669047151459095552285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (7591, 1), (264301, 1), (30060253, 1), (2194231898486471, 1)], hprime := hprime_11089, heq := rfl },
  { C := 3380195, D := 1824768, P := 2534496153473, Q := 2347450560000, lo := 607534, hi := 1215065, k := 14101451492765, N0 := 73395172874266264508165604896206107235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (947, 1), (1657, 1), (3617, 1), (7919, 1), (67715625168714925517, 1)], hprime := hprime_11090, heq := rfl },
  { C := 3380195, D := 1824768, P := 2534416169689, Q := 2347376478720, lo := 607580, hi := 1215157, k := 14099939964565, N0 := 73390540519551849390336678309238557035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (6373, 1), (18662233627, 1), (882362985993440251, 1)], hprime := hprime_11091, heq := rfl },
  { C := 3380195, D := 1824768, P := 2534296194013, Q := 2347265356800, lo := 607649, hi := 1215295, k := 14097672672265, N0 := 73383592261587840492192864493540895735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3907, 1), (384017, 1), (2028232976189548936017631, 1)], hprime := hprime_11092, heq := rfl },
  { C := 3380195, D := 1824768, P := 1842536442143, Q := 1706554886400, lo := 6077158, hi := 12154313, k := 1024843152515, N0 := 38789640434888255968108959719498351485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (4139, 1), (14957, 1), (205187, 1), (662987527869894229, 1)], hprime := hprime_11093, heq := rfl },
  { C := 3380195, D := 1824768, P := 2534176218337, Q := 2347154234880, lo := 607718, hi := 1215433, k := 14095405379965, N0 := 73376644332552968128368541955547631235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (9817, 1), (44278586593264584150774035231, 1)], hprime := hprime_11094, heq := rfl },
  { C := 3380195, D := 1824768, P := 2533956262931, Q := 2346950511360, lo := 607844, hi := 1215686, k := 14091248677415, N0 := 73363907316957765071325962704375565785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (228240119, 1), (13329172922368451552359061, 1)], hprime := hprime_11095, heq := rfl },
  { C := 3380195, D := 1824768, P := 2533876279147, Q := 2346876430080, lo := 607890, hi := 1215778, k := 14089737149215, N0 := 73359275949030759556455509950521205985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (234004612351172297983876967576903, 1)], hprime := hprime_11096, heq := rfl },
  { C := 3380195, D := 1824768, P := 2533816291309, Q := 2346820869120, lo := 607925, hi := 1215847, k := 14088603503065, N0 := 73355802519023170242812522007794218535, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (191, 1), (13681, 1), (21964439574996382617027143, 1)], hprime := hprime_11097, heq := rfl },
  { C := 3380195, D := 1824768, P := 2533756303471, Q := 2346765308160, lo := 607960, hi := 1215916, k := 14087469856915, N0 := 73352329171247865062749406884493330285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (434538841688622167961549757912937, 1)], hprime := hprime_11098, heq := rfl },
  { C := 3380195, D := 1824768, P := 2533716311579, Q := 2346728267520, lo := 607983, hi := 1215962, k := 14086714092815, N0 := 73350013651748930572473926146418348785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (37619, 1), (65029, 1), (27558941, 1), (2374556372877571, 1)], hprime := hprime_11099, heq := rfl },
  { C := 3380195, D := 1824768, P := 2533656323741, Q := 2346672706560, lo := 608017, hi := 1216031, k := 14085580446665, N0 := 73346540441027432281710599055494292535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83459, 1), (16545041531, 1), (2202679599538114621, 1)], hprime := hprime_11100, heq := rfl },
  { C := 3380195, D := 1824768, P := 2533356384551, Q := 2346394901760, lo := 608190, hi := 1216377, k := 14079912215915, N0 := 73329175620904202831592055892265499285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (131, 1), (22447, 1), (51169, 1), (15965668193, 1), (97369413247, 1)], hprime := hprime_11101, heq := rfl },
  { C := 3380195, D := 1824768, P := 2533296396713, Q := 2346339340800, lo := 608224, hi := 1216446, k := 14078778569765, N0 := 73325702903576409342307965717898038235, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (227233, 1), (644867, 1), (506108412815994601339, 1)], hprime := hprime_11102, heq := rfl },
  { C := 3380195, D := 1824768, P := 2533176421037, Q := 2346228218880, lo := 608294, hi := 1216584, k := 14076511277465, N0 := 73318757715617674764479403827441413735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (53, 1), (1223, 1), (6358059929442374163709850573, 1)], hprime := hprime_11103, heq := rfl },
  { C := 3380195, D := 1824768, P := 2533156425091, Q := 2346209698560, lo := 608305, hi := 1216607, k := 14076133395415, N0 := 73317600216270440609011260719919903785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3981911, 1), (29481191, 1), (25899083863945505459, 1)], hprime := hprime_11104, heq := rfl },
  { C := 3380195, D := 1824768, P := 2533096437253, Q := 2346154137600, lo := 608340, hi := 1216676, k := 14074999749265, N0 := 73314127773050260898326746610306106735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (4793, 1), (1014089, 1), (1385507, 1), (34726804997045827, 1)], hprime := hprime_11105, heq := rfl },
  { C := 3380195, D := 1824768, P := 2532976461577, Q := 2346043015680, lo := 608409, hi := 1216815, k := 14072732456965, N0 := 73307183133306753877697336849356810235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (67129, 1), (405553, 1), (24922231, 1), (73448802148067, 1)], hprime := hprime_11106, heq := rfl },
  { C := 3380195, D := 1824768, P := 2532916473739, Q := 2345987454720, lo := 608443, hi := 1216884, k := 14071598810815, N0 := 73303710936783426567752441198021310785, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (2179, 1), (52769, 1), (1545277, 1), (243673883, 1), (1432818551, 1)], hprime := hprime_11107, heq := rfl },
  { C := 3380195, D := 1824768, P := 2532696518333, Q := 2345783731200, lo := 608570, hi := 1217138, k := 14067442108265, N0 := 73290980253074101796360069042658883735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5347, 1), (568398705249227181568152734287, 1)], hprime := hprime_11108, heq := rfl },
  { C := 3380195, D := 1824768, P := 2532556546711, Q := 2345654088960, lo := 608651, hi := 1217299, k := 14064796933915, N0 := 73282879484521429513260396497956397285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3038891954572731889415732801076359, 1)], hprime := hprime_11109, heq := rfl },
  { C := 3380195, D := 1824768, P := 2532216615629, Q := 2345339243520, lo := 608848, hi := 1217692, k := 14058372939065, N0 := 73263208053396713377352594701146702535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (5291497, 1), (764567706299, 1), (107276876682329, 1)], hprime := hprime_11110, heq := rfl },
  { C := 3380195, D := 1824768, P := 2531956668331, Q := 2345098479360, lo := 608998, hi := 1217993, k := 14053460472415, N0 := 73248166976000831775496814218602810785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (1049, 1), (5519911813103, 1), (1461192446654683, 1)], hprime := hprime_11111, heq := rfl },
  { C := 3380195, D := 1824768, P := 2531916676439, Q := 2345061438720, lo := 609021, hi := 1218039, k := 14052704708315, N0 := 73245853101147579956818789869049813285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4080931, 1), (744280299217511964184814989, 1)], hprime := hprime_11112, heq := rfl },
  { C := 3380195, D := 1824768, P := 1842416466467, Q := 1706443764480, lo := 6090236, hi := 12180469, k := 1022575860215, N0 := 38784589056433117734751429212106302985, pe := [(5, 1), (7, 1), (13, 3), (31, 1), (53, 1), (93481, 1), (1242503, 1), (83823317, 1), (31531010671, 1)], hprime := hprime_11113, heq := rfl },
  { C := 3380195, D := 1824768, P := 2531776704817, Q := 2344931796480, lo := 609102, hi := 1218201, k := 14050059533965, N0 := 73237754826974193058975259513605669235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3037020726807969855234304769380289, 1)], hprime := hprime_11114, heq := rfl },
  { C := 3380195, D := 1824768, P := 193287613927, Q := 179023004160, lo := 609270, hi := 1218536, k := 1072352093995, N0 := 426866695961711344949426318187272405, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (239, 1), (109695359, 1), (134982347, 1), (5001979142101, 1)], hprime := hprime_11115, heq := rfl },
  { C := 3380195, D := 1824768, P := 2531076846707, Q := 2344283585280, lo := 609507, hi := 1219012, k := 14036833662215, N0 := 73197270171743796145447221322849716985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (103500737, 1), (4563971051, 1), (6425712569982697, 1)], hprime := hprime_11116, heq := rfl },
  { C := 3380195, D := 1824768, P := 2531056850761, Q := 2344265064960, lo := 609519, hi := 1219035, k := 14036455780165, N0 := 73196113631773210215077594441966031035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (6619, 1), (24135415201384622778977350169, 1)], hprime := hprime_11117, heq := rfl },
  { C := 3380195, D := 1824768, P := 2531016858869, Q := 2344228024320, lo := 609542, hi := 1219081, k := 14035700016065, N0 := 73193800579242799732198298286674025535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (197, 1), (1483, 1), (125941, 1), (6345548462939824875923, 1)], hprime := hprime_11118, heq := rfl },
  { C := 3380195, D := 1824768, P := 2530816899409, Q := 2344042821120, lo := 609658, hi := 1219313, k := 14031921195565, N0 := 73182235864805974875000969639721326035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (821, 1), (1699, 1), (2251, 1), (1266723532537873078567, 1)], hprime := hprime_11119, heq := rfl },
  { C := 3380195, D := 1824768, P := 1842356478629, Q := 1706388203520, lo := 6096797, hi := 12193591, k := 1021442214065, N0 := 38782063490553974818442473187549427535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (326873, 1), (537134267, 1), (315852079405386131, 1)], hprime := hprime_11120, heq := rfl },
  { C := 3380195, D := 1824768, P := 2530576948057, Q := 2343820577280, lo := 609797, hi := 1219592, k := 14027386610965, N0 := 73168359413555285672202309948294208235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5333, 1), (2667548676413, 1), (213280973519836841, 1)], hprime := hprime_11121, heq := rfl },
  { C := 3380195, D := 1824768, P := 2530516960219, Q := 2343765016320, lo := 609832, hi := 1219662, k := 14026252964815, N0 := 73164890506323323705452327074002676785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4105727030587153, 1), (738967585773229403, 1)], hprime := hprime_11122, heq := rfl },
  { C := 3380195, D := 1824768, P := 1793566370389, Q := 1661198622720, lo := 60985851, hi := 121971700, k := 99410012065, N0 := 36755168801469821716907505071470909535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (347, 1), (661, 1), (823796869057, 1), (8066406127028611, 1)], hprime := hprime_11123, heq := rfl },
  { C := 3380195, D := 1824768, P := 1842336482683, Q := 1706369683200, lo := 6098987, hi := 12197971, k := 1021064332015, N0 := 38781221653534768098246126250347379985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (258949, 1), (948089, 1), (5149337, 1), (1272095036776127, 1)], hprime := hprime_11124, heq := rfl },
  { C := 3380195, D := 1824768, P := 2530297004813, Q := 2343561292800, lo := 609960, hi := 1219917, k := 14022096262265, N0 := 73152171883349005192441301767801465735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (159656409274308423873416418625231, 1)], hprime := hprime_11125, heq := rfl },
  { C := 3380195, D := 1824768, P := 2530117041299, Q := 2343394609920, lo := 610065, hi := 1220126, k := 14018695323815, N0 := 73141766559601949563049191075170557785, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (487, 1), (52336208455136696841236698403, 1)], hprime := hprime_11126, heq := rfl },
  { C := 3380195, D := 1824768, P := 2529977069677, Q := 2343264967680, lo := 610146, hi := 1220289, k := 14016050149465, N0 := 73133674041688452015796758079553357735, pe := [(5, 1), (7, 3), (13, 2), (53, 1), (1699, 1), (845918501, 1), (3312598423487296303, 1)], hprime := hprime_11127, heq := rfl },
  { C := 3380195, D := 1824768, P := 135155549201, Q := 125181080640, lo := 610209, hi := 1220415, k := 748683108845, N0 := 208714193939596178109395463261543955, pe := [(5, 1), (7, 1), (23, 1), (809608139, 1), (320244175075164369208229, 1)], hprime := hprime_11128, heq := rfl },
  { C := 3380195, D := 1824768, P := 2529617142649, Q := 2342931601920, lo := 610355, hi := 1220708, k := 14009248272565, N0 := 73112866765717990233787322290761609035, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (4129, 1), (5303, 1), (3220116477125180441515549, 1)], hprime := hprime_11129, heq := rfl },
  { C := 3380195, D := 1824768, P := 2529517162919, Q := 2342839000320, lo := 610414, hi := 1220824, k := 14007358862315, N0 := 73107087492210232814433888695763979285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67, 1), (379, 1), (3361, 1), (623008591, 1), (1966064030225597, 1)], hprime := hprime_11130, heq := rfl },
  { C := 3380195, D := 1824768, P := 2529317203459, Q := 2342653797120, lo := 610530, hi := 1221057, k := 14003580041815, N0 := 73095529630463752422225961667652879785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (1559, 1), (63719, 1), (474761741, 1), (1053617403414379, 1)], hprime := hprime_11131, heq := rfl },
  { C := 3380195, D := 1824768, P := 2529277211567, Q := 2342616756480, lo := 610553, hi := 1221104, k := 14002824277715, N0 := 73093218167757501855224206687932125485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (151, 1), (3449, 1), (737027579, 1), (1128074796954195637, 1)], hprime := hprime_11132, heq := rfl },
  { C := 3380195, D := 1824768, P := 2529197227783, Q := 2342542675200, lo := 610600, hi := 1221197, k := 14001312749515, N0 := 73088595351988046232660527154392082485, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (41, 1), (53, 1), (149, 1), (191, 1), (16607, 1), (100298743, 1), (4136479065853, 1)], hprime := hprime_11133, heq := rfl },
  { C := 3380195, D := 1824768, P := 2528977272377, Q := 2342338951680, lo := 610728, hi := 1221453, k := 13997156046965, N0 := 73075883362417981161759242615229540235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (107, 1), (10367314537, 1), (30693523625486672539, 1)], hprime := hprime_11134, heq := rfl },
  { C := 3380195, D := 1824768, P := 2528857296701, Q := 2342227829760, lo := 610798, hi := 1221593, k := 13994888754665, N0 := 73068950015908161819432366722131200535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (6460598581327670036957097164761, 1)], hprime := hprime_11135, heq := rfl },
  { C := 3380195, D := 1824768, P := 2528677333187, Q := 2342061146880, lo := 610903, hi := 1221803, k := 13991487816215, N0 := 73058550612885563807791099028179434985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (701, 1), (5807, 1), (7727, 1), (225383, 1), (32872938100593469, 1)], hprime := hprime_11136, heq := rfl },
  { C := 3380195, D := 1824768, P := 2528617345349, Q := 2342005585920, lo := 610938, hi := 1221873, k := 13990354170065, N0 := 73055084309675932737737088769047711535, pe := [(5, 1), (7, 1), (13, 1), (29, 2), (31, 1), (53, 1), (116199829389287903498371265779, 1)], hprime := hprime_11137, heq := rfl },
  { C := 3380195, D := 1824768, P := 2528597349403, Q := 2341987065600, lo := 610950, hi := 1221897, k := 13989976288015, N0 := 73053928893546563299625723753654047985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (12570115515565812036485912291579, 1)], hprime := hprime_11138, heq := rfl },
  { C := 3380195, D := 1824768, P := 2528477373727, Q := 2341875943680, lo := 611020, hi := 1222037, k := 13987708995715, N0 := 73046996588645676315977236906619631485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (1069129359550639, 1), (25073005643910577, 1)], hprime := hprime_11139, heq := rfl },
  { C := 3380195, D := 1824768, P := 2528417385889, Q := 2341820382720, lo := 611055, hi := 1222107, k := 13986575349565, N0 := 73043530559543659024522802712241572035, pe := [(5, 1), (7, 1), (13, 5), (17, 1), (53, 1), (1622773, 1), (3844274462143893960109, 1)], hprime := hprime_11140, heq := rfl },
  { C := 3380195, D := 1824768, P := 2528357398051, Q := 2341764821760, lo := 611090, hi := 1222177, k := 13985441703415, N0 := 73040064612673925866648241337289611785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (104442169507709360845157530135471, 1)], hprime := hprime_11141, heq := rfl },
  { C := 3380195, D := 1824768, P := 2528297410213, Q := 2341709260800, lo := 611125, hi := 1222247, k := 13984308057265, N0 := 73036598748036476842353552781763750735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1283, 1), (337231844267524558629941772769, 1)], hprime := hprime_11142, heq := rfl },
  { C := 3380195, D := 1824768, P := 2528257418321, Q := 2341672220160, lo := 611148, hi := 1222294, k := 13983552293165, N0 := 73034288217296113122590356422205454035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (184597295785963, 1), (125239955458305953, 1)], hprime := hprime_11143, heq := rfl },
  { C := 3380195, D := 1824768, P := 2528177434537, Q := 2341598138880, lo := 611195, hi := 1222387, k := 13982040764965, N0 := 73029667265458431194503794128990326235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (24113, 1), (154306699, 1), (12147900500448579241, 1)], hprime := hprime_11144, heq := rfl },
  { C := 3380195, D := 1824768, P := 1842216507007, Q := 1706258561280, lo := 6112162, hi := 12224321, k := 1018797039715, N0 := 38776170823294857422087747872462659485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6353, 1), (702329, 1), (437645052577, 1), (823447989911, 1)], hprime := hprime_11145, heq := rfl },
  { C := 3380195, D := 1824768, P := 2527777515617, Q := 2341227732480, lo := 611429, hi := 1222855, k := 13974483123965, N0 := 73006564699130931782867591180943999235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2029, 1), (11027, 1), (232519163, 1), (20066816375478329, 1)], hprime := hprime_11146, heq := rfl },
  { C := 3380195, D := 1824768, P := 2527757519671, Q := 2341209212160, lo := 611441, hi := 1222878, k := 13974105241915, N0 := 73005409666752221634795632656205465285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (13185191, 1), (229605005009369051314597249, 1)], hprime := hprime_11147, heq := rfl },
  { C := 3380195, D := 1824768, P := 2527717527779, Q := 2341172171520, lo := 611464, hi := 1222925, k := 13973349477815, N0 := 73003099629405562716511673213203763785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3027290053054346370164282530093459, 1)], hprime := hprime_11148, heq := rfl },
  { C := 3380195, D := 1824768, P := 2527657539941, Q := 2341116610560, lo := 611499, hi := 1222995, k := 13972215831665, N0 := 72999634641912477783735628064889627535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (2129, 1), (4027, 1), (15351410790440841181721401, 1)], hprime := hprime_11149, heq := rfl },
  { C := 3380195, D := 1824768, P := 2527277616967, Q := 2340764724480, lo := 611721, hi := 1223440, k := 13965036072715, N0 := 72977691630739315867064388710017290485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (3029705017, 1), (32221133613499193675057, 1)], hprime := hprime_11150, heq := rfl },
  { C := 3380195, D := 1824768, P := 2527157641291, Q := 2340653602560, lo := 611792, hi := 1223580, k := 13962768780415, N0 := 72970762944058930760930305917731238785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (6427, 1), (18521953872077, 1), (306258696827687, 1)], hprime := hprime_11151, heq := rfl },
  { C := 3380195, D := 1824768, P := 2527097653453, Q := 2340598041600, lo := 611827, hi := 1223651, k := 13961635134265, N0 := 72967298724067164408233073750727361735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (97326287, 1), (91437495847, 1), (340005954957301, 1)], hprime := hprime_11152, heq := rfl },
  { C := 3380195, D := 1824768, P := 2526857702101, Q := 2340375797760, lo := 611968, hi := 1223932, k := 13957100549665, N0 := 72953442666422940333242873276972845535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (631, 1), (16633, 1), (21289634453, 1), (1041470615575147, 1)], hprime := hprime_11153, heq := rfl },
  { C := 3380195, D := 1824768, P := 2526797714263, Q := 2340320236800, lo := 612003, hi := 1224002, k := 13955966903515, N0 := 72949978857592594648445005207099464485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (130470663727, 1), (23185957335396691607657, 1)], hprime := hprime_11154, heq := rfl },
  { C := 3380195, D := 1824768, P := 2526757722371, Q := 2340283196160, lo := 612026, hi := 1224049, k := 13955211139415, N0 := 72947669697390299821679689171309487785, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (7741, 1), (3379819, 1), (532811895593214433813, 1)], hprime := hprime_11155, heq := rfl },
  { C := 3380195, D := 1824768, P := 2526617750749, Q := 2340153553920, lo := 612108, hi := 1224214, k := 13952565965065, N0 := 72939587924495262395530637914035916535, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (587, 1), (2341961248037, 1), (10838325640922737, 1)], hprime := hprime_11156, heq := rfl },
  { C := 3380195, D := 1824768, P := 2526577758857, Q := 2340116513280, lo := 612132, hi := 1224261, k := 13951810200965, N0 := 72937278928757535835925067517098138235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (521, 1), (5805298661186225458857773832209, 1)], hprime := hprime_11157, heq := rfl },
  { C := 3380195, D := 1824768, P := 2526397795343, Q := 2339949830400, lo := 612237, hi := 1224472, k := 13948409262515, N0 := 72926888900215329052389301237721681485, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (11282995417, 1), (5057083669852794576539, 1)], hprime := hprime_11158, heq := rfl },
  { C := 3380195, D := 1824768, P := 2526157843991, Q := 2339727586560, lo := 612378, hi := 1224754, k := 13943874677915, N0 := 72913036680077697877793165670518461285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (166679, 1), (875627, 1), (20716571776766278708723, 1)], hprime := hprime_11159, heq := rfl },
  { C := 3380195, D := 1824768, P := 2525897896693, Q := 2339486822400, lo := 612531, hi := 1225059, k := 13938962211265, N0 := 72898031593011505406061722490130652735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (677, 1), (65449211, 1), (521522329, 1), (130816505515403, 1)], hprime := hprime_11160, heq := rfl },
  { C := 3380195, D := 1824768, P := 2525657945341, Q := 2339264578560, lo := 612672, hi := 1225342, k := 13934427626665, N0 := 72884182113950012017461347570464072535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (619, 1), (45013, 1), (1778228538220000233341927, 1)], hprime := hprime_11161, heq := rfl },
  { C := 3380195, D := 1824768, P := 2525597957503, Q := 2339209017600, lo := 612708, hi := 1225412, k := 13933293980515, N0 := 72880719949765349004260935889112675485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (728216659, 1), (4150159405595789632968821, 1)], hprime := hprime_11162, heq := rfl },
  { C := 3380195, D := 1824768, P := 2525557965611, Q := 2339171976960, lo := 612731, hi := 1225459, k := 13932538216415, N0 := 72878411885993509291893924112337354785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (1493, 1), (3823, 1), (41672473, 1), (49641131, 1), (19688527399, 1)], hprime := hprime_11163, heq := rfl },
  { C := 3380195, D := 1824768, P := 2525378002097, Q := 2339005294080, lo := 612837, hi := 1225671, k := 13929137277965, N0 := 72868026051297793320931671623691957235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (1559, 1), (20441, 1), (496441544389504573363841, 1)], hprime := hprime_11164, heq := rfl },
  { C := 3380195, D := 1824768, P := 2525318014259, Q := 2338949733120, lo := 612872, hi := 1225742, k := 13928003631815, N0 := 72864564270863789597770666432995689785, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (6373, 1), (109149376489, 1), (101017233992886829, 1)], hprime := hprime_11165, heq := rfl },
  { C := 3380195, D := 1824768, P := 135139029547, Q := 125165779200, lo := 613004, hi := 1226004, k := 745178829535, N0 := 208663174489391778811269988186418465, pe := [(5, 1), (7, 2), (23, 1), (2937670666459, 1), (12605172204179750801, 1)], hprime := hprime_11166, heq := rfl },
  { C := 3380195, D := 1824768, P := 2525078062907, Q := 2338727489280, lo := 613014, hi := 1226024, k := 13923469047215, N0 := 72850717971450616040925373864471611985, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (12345847, 1), (291587651137, 1), (17126178727549, 1)], hprime := hprime_11167, heq := rfl },
  { C := 3380195, D := 1824768, P := 2524898099393, Q := 2338560806400, lo := 613120, hi := 1226237, k := 13920068108765, N0 := 72840334110329719275880069042052595235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (571, 1), (7419233249027798485710176843, 1)], hprime := hprime_11168, heq := rfl },
  { C := 3380195, D := 1824768, P := 2524818115609, Q := 2338486725120, lo := 613167, hi := 1226331, k := 13918556580565, N0 := 72835719298502585988424010599319541035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2161, 1), (1729074148853, 1), (808330121533589173, 1)], hprime := hprime_11169, heq := rfl },
  { C := 3380195, D := 1824768, P := 1842036543493, Q := 1706091878400, lo := 6132035, hi := 12264067, k := 1015396101265, N0 := 38768595194677122409699226451331322735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (89, 1), (6977, 1), (89276276907178069072039297, 1)], hprime := hprime_11170, heq := rfl },
  { C := 3380195, D := 1824768, P := 2524578164257, Q := 2338264481280, lo := 613308, hi := 1226614, k := 13914021995965, N0 := 72821875740165550217574478678332103235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (10746530487464875853258663252569, 1)], hprime := hprime_11171, heq := rfl },
  { C := 3380195, D := 1824768, P := 2524298221013, Q := 2338005196800, lo := 613474, hi := 1226944, k := 13908731647265, N0 := 72805726585025198741754119563352320735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1904281, 1), (54670021159790104960671761, 1)], hprime := hprime_11172, heq := rfl },
  { C := 3380195, D := 1824768, P := 2524118257499, Q := 2337838513920, lo := 613580, hi := 1227157, k := 13905330708815, N0 := 72795345930963383186323854698551172785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (154246583, 1), (3622279483259, 1), (5402799362647, 1)], hprime := hprime_11173, heq := rfl },
  { C := 3380195, D := 1824768, P := 2524058269661, Q := 2337782952960, lo := 613615, hi := 1227228, k := 13904197062665, N0 := 72791885877407346268340178715802988535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (72503, 1), (19581323, 1), (48408403, 1), (263002859261, 1)], hprime := hprime_11174, heq := rfl },
  { C := 3380195, D := 1824768, P := 2523978285877, Q := 2337708871680, lo := 613663, hi := 1227322, k := 13902685534465, N0 := 72787272600582850141041746235690452735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (658895849, 1), (1159357259, 1), (5923907779637, 1)], hprime := hprime_11175, heq := rfl },
  { C := 3380195, D := 1824768, P := 2523918298039, Q := 2337653310720, lo := 613698, hi := 1227393, k := 13901551888315, N0 := 72783812738902142868077773498269833285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (121296209354633, 1), (50677923880229453, 1)], hprime := hprime_11176, heq := rfl },
  { C := 3380195, D := 1824768, P := 2523798322363, Q := 2337542188800, lo := 613769, hi := 1227535, k := 13899284596015, N0 := 72776893262237580722889446481706891985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1663, 1), (1355293, 1), (1339000692286497029519321, 1)], hprime := hprime_11177, heq := rfl },
  { C := 3380195, D := 1824768, P := 2523678346687, Q := 2337431066880, lo := 613840, hi := 1227677, k := 13897017303715, N0 := 72769974114502155112020610742848347485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (11299, 1), (38152843009235576119509243923, 1)], hprime := hprime_11178, heq := rfl },
  { C := 3380195, D := 1824768, P := 2523578366957, Q := 2337338465280, lo := 613899, hi := 1227795, k := 13895127893465, N0 := 72764208409321279733346192353157085735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1541453, 1), (6474883, 1), (302321010348099207611, 1)], hprime := hprime_11179, heq := rfl },
  { C := 3380195, D := 1824768, P := 2523498383173, Q := 2337264384000, lo := 613947, hi := 1227890, k := 13893616365265, N0 := 72759596009641147697566403280256274735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (2399, 1), (174487, 1), (5696771, 1), (47641777, 1), (396385877, 1)], hprime := hprime_11180, heq := rfl },
  { C := 3380195, D := 1824768, P := 2523398403443, Q := 2337171782400, lo := 614006, hi := 1228008, k := 13891726955015, N0 := 72753830715621692986791348987695508985, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (14861839301544976500490026543113, 1)], hprime := hprime_11181, heq := rfl },
  { C := 3380195, D := 1824768, P := 2523318419659, Q := 2337097701120, lo := 614053, hi := 1228103, k := 13890215426815, N0 := 72749218644870697485331051192499094785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (383, 1), (463333147753118655577659887669, 1)], hprime := hprime_11182, heq := rfl },
  { C := 3380195, D := 1824768, P := 2523078468307, Q := 2336875457280, lo := 614195, hi := 1228387, k := 13885680842215, N0 := 72735383309762075072468801214121576985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (20320221734441, 1), (7812255203947246441, 1)], hprime := hprime_11183, heq := rfl },
  { C := 3380195, D := 1824768, P := 2522898504793, Q := 2336708774400, lo := 614302, hi := 1228601, k := 13882279903765, N0 := 72725007671869591665410778334312480235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3121361, 1), (966167689419906621036705049, 1)], hprime := hprime_11184, heq := rfl },
  { C := 3380195, D := 1824768, P := 1841936563763, Q := 1705999276800, lo := 6143133, hi := 12286263, k := 1013506691015, N0 := 38764386831903930144516219959582076985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (439, 1), (7487, 1), (21264024457771856424605101, 1)], hprime := hprime_11185, heq := rfl },
  { C := 3380195, D := 1824768, P := 2522718541279, Q := 2336542091520, lo := 614409, hi := 1228814, k := 13878878965315, N0 := 72714632774067665460571610829338276285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (197, 1), (84463, 1), (533809, 1), (182309797, 1), (16478871881, 1)], hprime := hprime_11186, heq := rfl },
  { C := 3380195, D := 1824768, P := 193232068849, Q := 178971555840, lo := 614424, hi := 1228844, k := 1063051044685, N0 := 426621387902006857181606239949838515, pe := [(5, 1), (7, 1), (269, 1), (433, 1), (9973, 1), (17242769, 1), (608557437399323521, 1)], hprime := hprime_11187, heq := rfl },
  { C := 3380195, D := 1824768, P := 2522678549387, Q := 2336505050880, lo := 614432, hi := 1228861, k := 13878123201215, N0 := 72712327341728918022760529274198129985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3015899, 1), (1553822312639, 1), (643431965136799, 1)], hprime := hprime_11188, heq := rfl },
  { C := 3380195, D := 1824768, P := 2522618561549, Q := 2336449489920, lo := 614468, hi := 1228933, k := 13876989555065, N0 := 72708869261747700310693800957676326535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (83, 1), (991, 1), (1051, 1), (571762708728375758197823, 1)], hprime := hprime_11189, heq := rfl },
  { C := 3380195, D := 1824768, P := 2522418602089, Q := 2336264286720, lo := 614586, hi := 1229170, k := 13873210734565, N0 := 72697342922376804457437121376236587035, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (11971, 1), (20140943701183, 1), (57618412883189, 1)], hprime := hprime_11190, heq := rfl },
  { C := 3380195, D := 1824768, P := 2522378610197, Q := 2336227246080, lo := 614610, hi := 1229217, k := 13872454970465, N0 := 72695037764145670798225615885850104735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1117, 1), (2698760388631156950616761407017, 1)], hprime := hprime_11191, heq := rfl },
  { C := 3380195, D := 1824768, P := 2522318622359, Q := 2336171685120, lo := 614646, hi := 1229289, k := 13871321324315, N0 := 72691580095325873754058251666458797285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (135379209437, 1), (37803287964277803263, 1)], hprime := hprime_11192, heq := rfl },
  { C := 3380195, D := 1824768, P := 2522258634521, Q := 2336116124160, lo := 614681, hi := 1229360, k := 13870187678165, N0 := 72688122508738360843470760266493589035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (691, 1), (2053, 1), (123718597549, 1), (65300792453909, 1)], hprime := hprime_11193, heq := rfl },
  { C := 3380195, D := 1824768, P := 2522018683169, Q := 2335893880320, lo := 614824, hi := 1229645, k := 13865653093565, N0 := 72674292984711150536919522860893748035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5197, 1), (6143, 1), (244547, 1), (386009486157401730457, 1)], hprime := hprime_11194, heq := rfl },
  { C := 3380195, D := 1824768, P := 2521818723709, Q := 2335708677120, lo := 614943, hi := 1229883, k := 13861874273065, N0 := 72662769386416392469658603926990648535, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (331, 1), (16924883, 1), (21538519, 1), (609075760983827, 1)], hprime := hprime_11195, heq := rfl },
  { C := 3380195, D := 1824768, P := 2521718743979, Q := 2335616075520, lo := 615002, hi := 1230002, k := 13859984862815, N0 := 72657007929903530659277614540981178785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (430419762032543648939768457930637, 1)], hprime := hprime_11196, heq := rfl },
  { C := 3380195, D := 1824768, P := 2521578772357, Q := 2335486433280, lo := 615086, hi := 1230168, k := 13857339688465, N0 := 72648942274536183414783635891223050735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (907, 1), (143699, 1), (337853, 1), (53532041, 1), (182575027543, 1)], hprime := hprime_11197, heq := rfl },
  { C := 3380195, D := 1824768, P := 2521418804789, Q := 2335338270720, lo := 615181, hi := 1230358, k := 13854316632065, N0 := 72639724930903014121132526706721089535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2372309257, 1), (1269742397423414257227037, 1)], hprime := hprime_11198, heq := rfl },
  { C := 3380195, D := 1824768, P := 2521298829113, Q := 2335227148800, lo := 615252, hi := 1230501, k := 13852049339765, N0 := 72632812306928796440933601308999748235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (430276427279575820863917545742127, 1)], hprime := hprime_11199, heq := rfl }]
