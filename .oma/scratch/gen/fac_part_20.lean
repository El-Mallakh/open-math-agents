-- fac_part_20.lean (t387): gap-table entries 8000..8399 (400 entries).
-- hprime_8000.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_8000 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (191, 1), (1307, 1), (74381146532182973180206109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP191
  · exact FacP0.primeP1307
  · exact FacP26.primeP74381146532182973180206109

private theorem hprime_8001 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (3581, 1), (38655031963, 1), (687263463312994327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP3581
  · exact FacP13.primeP38655031963
  · exact FacP21.primeP687263463312994327

private theorem hprime_8002 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1279, 1), (6311, 1), (223919447130336620253537061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1279
  · exact FacP0.primeP6311
  · exact FacP26.primeP223919447130336620253537061

private theorem hprime_8003 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (3001, 1), (3606065471287832717559814277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP3001
  · exact FacP27.primeP3606065471287832717559814277

private theorem hprime_8004 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (3974085883, 1), (64963870608307766229269, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP3974085883
  · exact FacP24.primeP64963870608307766229269

private theorem hprime_8005 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (58131467, 1), (1030100705357, 1), (2321237088887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP58131467
  · exact FacP15.primeP1030100705357
  · exact FacP16.primeP2321237088887

private theorem hprime_8006 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (131849, 1), (20443081, 1), (23114694830301436639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP3.primeP131849
  · exact FacP8.primeP20443081
  · exact FacP22.primeP23114694830301436639

private theorem hprime_8007 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67141, 1), (1916939, 1), (14037109123180820182861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP67141
  · exact FacP6.primeP1916939
  · exact FacP24.primeP14037109123180820182861

private theorem hprime_8008 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1806093991140992964389471599830389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1806093991140992964389471599830389

private theorem hprime_8009 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (61, 1), (89, 1), (1223, 1), (1493, 1), (14014354442604311205803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP89
  · exact FacP0.primeP1223
  · exact FacP0.primeP1493
  · exact FacP24.primeP14014354442604311205803

private theorem hprime_8010 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (151, 1), (1979, 1), (52951659239, 1), (708871762388729, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP1979
  · exact FacP14.primeP52951659239
  · exact FacP18.primeP708871762388729

private theorem hprime_8011 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 2), (23, 1), (208524210997, 1), (872923904467836497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP14.primeP208524210997
  · exact FacP21.primeP872923904467836497

private theorem hprime_8012 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (2437, 1), (65714969, 1), (36254528614519766533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP0.primeP2437
  · exact FacP9.primeP65714969
  · exact FacP22.primeP36254528614519766533

private theorem hprime_8013 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2131, 1), (807077, 1), (15513643021, 1), (2182940453357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP2131
  · exact FacP5.primeP807077
  · exact FacP13.primeP15513643021
  · exact FacP16.primeP2182940453357

private theorem hprime_8014 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6989009, 1), (25470919, 1), (415114229, 1), (24430625071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP6989009
  · exact FacP8.primeP25470919
  · exact FacP11.primeP415114229
  · exact FacP13.primeP24430625071

private theorem hprime_8015 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (383, 1), (1055851, 1), (60483497, 1), (4846302048055903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP6.primeP1055851
  · exact FacP9.primeP60483497
  · exact FacP19.primeP4846302048055903

private theorem hprime_8016 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (17, 1), (53, 1), (3089, 1), (100218541064024546308206871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP3089
  · exact FacP26.primeP100218541064024546308206871

private theorem hprime_8017 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2999, 1), (3863, 1), (5371482560996884899051883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP2999
  · exact FacP0.primeP3863
  · exact FacP26.primeP5371482560996884899051883

private theorem hprime_8018 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61178479, 1), (3861734099, 1), (7638104589513829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP61178479
  · exact FacP12.primeP3861734099
  · exact FacP19.primeP7638104589513829

private theorem hprime_8019 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (670297, 1), (13665179542422683000392001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP5.primeP670297
  · exact FacP26.primeP13665179542422683000392001

private theorem hprime_8020 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1803911953493696362170116570595559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1803911953493696362170116570595559

private theorem hprime_8021 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (41, 1), (53, 1), (175729643, 1), (1106245771, 1), (13313032948429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP10.primeP175729643
  · exact FacP11.primeP1106245771
  · exact FacP16.primeP13313032948429

private theorem hprime_8022 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (56813, 1), (324847, 1), (110962088947, 1), (880820523377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP56813
  · exact FacP4.primeP324847
  · exact FacP14.primeP110962088947
  · exact FacP15.primeP880820523377

private theorem hprime_8023 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (397, 1), (1879, 1), (3673, 1), (480573077, 1), (68834638493729, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP397
  · exact FacP0.primeP1879
  · exact FacP0.primeP3673
  · exact FacP11.primeP480573077
  · exact FacP17.primeP68834638493729

private theorem hprime_8024 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (64965127231, 1), (27759990932446629350939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP64965127231
  · exact FacP24.primeP27759990932446629350939

private theorem hprime_8025 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (19, 1), (53, 1), (132398695110343, 1), (14629838095155083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP18.primeP132398695110343
  · exact FacP19.primeP14629838095155083

private theorem hprime_8026 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (106073324097838500314036786013827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP106073324097838500314036786013827

private theorem hprime_8027 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (797, 1), (2957, 1), (670279, 1), (30527543, 1), (2876258588081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP797
  · exact FacP0.primeP2957
  · exact FacP5.primeP670279
  · exact FacP9.primeP30527543
  · exact FacP16.primeP2876258588081

private theorem hprime_8028 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (7459192001, 1), (34526967310005511280237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP7459192001
  · exact FacP24.primeP34526967310005511280237

private theorem hprime_8029 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (359, 1), (557, 1), (1287769830212005732002781529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP0.primeP557
  · exact FacP27.primeP1287769830212005732002781529

private theorem hprime_8030 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (920333, 1), (1958337347214632221316860573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP920333
  · exact FacP27.primeP1958337347214632221316860573

private theorem hprime_8031 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (8741, 1), (855514987945273863156582319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP0.primeP8741
  · exact FacP27.primeP855514987945273863156582319

private theorem hprime_8032 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (797399, 1), (2259695633454209078197701991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP797399
  · exact FacP27.primeP2259695633454209078197701991

private theorem hprime_8033 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (67, 1), (201007, 1), (3111382325763788499396067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP4.primeP201007
  · exact FacP25.primeP3111382325763788499396067

private theorem hprime_8034 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (46883144578279, 1), (5490149121409386803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP46883144578279
  · exact FacP22.primeP5490149121409386803

private theorem hprime_8035 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (83, 1), (113, 1), (100943, 1), (146387840794372476033719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP113
  · exact FacP3.primeP100943
  · exact FacP25.primeP146387840794372476033719

private theorem hprime_8036 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (22091, 1), (836982901, 1), (3359609438769355451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP22091
  · exact FacP11.primeP836982901
  · exact FacP21.primeP3359609438769355451

private theorem hprime_8037 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (31669915967, 1), (56878105007641681661077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP31669915967
  · exact FacP24.primeP56878105007641681661077

private theorem hprime_8038 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1439, 1), (344613878797, 1), (443827138374203369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1439
  · exact FacP15.primeP344613878797
  · exact FacP21.primeP443827138374203369

private theorem hprime_8039 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1272211, 1), (1415407333283091979319524699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1272211
  · exact FacP27.primeP1415407333283091979319524699

private theorem hprime_8040 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (1807061, 1), (14871587636328237721777447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP6.primeP1807061
  · exact FacP26.primeP14871587636328237721777447

private theorem hprime_8041 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (42443, 1), (277069147, 1), (21872319942984355547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP42443
  · exact FacP10.primeP277069147
  · exact FacP22.primeP21872319942984355547

private theorem hprime_8042 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (1153, 1), (5187151809007711479721443803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP1153
  · exact FacP27.primeP5187151809007711479721443803

private theorem hprime_8043 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (383, 1), (514868873, 1), (294397414516348141121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP11.primeP514868873
  · exact FacP23.primeP294397414516348141121

private theorem hprime_8044 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (31069, 1), (71287, 1), (229897, 1), (3533856272794518499, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP31069
  · exact FacP3.primeP71287
  · exact FacP4.primeP229897
  · exact FacP21.primeP3533856272794518499

private theorem hprime_8045 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (29496006961390302014375338904599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP29.primeP29496006961390302014375338904599

private theorem hprime_8046 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (23563, 1), (62477, 1), (193841, 1), (88456481, 1), (71271111809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP23563
  · exact FacP2.primeP62477
  · exact FacP4.primeP193841
  · exact FacP9.primeP88456481
  · exact FacP14.primeP71271111809

private theorem hprime_8047 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4278049, 1), (5276423, 1), (79692705538895791057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP4278049
  · exact FacP7.primeP5276423
  · exact FacP22.primeP79692705538895791057

private theorem hprime_8048 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (18691, 1), (1427116999279, 1), (67423882724114701, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP18691
  · exact FacP15.primeP1427116999279
  · exact FacP20.primeP67423882724114701

private theorem hprime_8049 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (150517, 1), (15691055745041, 1), (761481298288147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP150517
  · exact FacP17.primeP15691055745041
  · exact FacP18.primeP761481298288147

private theorem hprime_8050 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (53959, 1), (21723641, 1), (1534202271702928097861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP53959
  · exact FacP8.primeP21723641
  · exact FacP23.primeP1534202271702928097861

private theorem hprime_8051 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (149, 1), (467, 1), (1539961, 1), (1290963586462227657731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP467
  · exact FacP6.primeP1539961
  · exact FacP23.primeP1290963586462227657731

private theorem hprime_8052 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1493, 1), (3463, 1), (42562554794550303049143643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1493
  · exact FacP0.primeP3463
  · exact FacP26.primeP42562554794550303049143643

private theorem hprime_8053 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (243628787, 1), (121627067801, 1), (60675491922697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP243628787
  · exact FacP14.primeP121627067801
  · exact FacP17.primeP60675491922697

private theorem hprime_8054 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (22105871, 1), (4241872121, 1), (1009020161642971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP8.primeP22105871
  · exact FacP12.primeP4241872121
  · exact FacP18.primeP1009020161642971

private theorem hprime_8055 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (349, 1), (65671069, 1), (2285052761, 1), (1107198637009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP9.primeP65671069
  · exact FacP12.primeP2285052761
  · exact FacP15.primeP1107198637009

private theorem hprime_8056 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (10993, 1), (318436177, 1), (1293382838512883477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP397
  · exact FacP1.primeP10993
  · exact FacP10.primeP318436177
  · exact FacP21.primeP1293382838512883477

private theorem hprime_8057 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (31, 1), (53, 1), (637140643047872389018588450009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP28.primeP637140643047872389018588450009

private theorem hprime_8058 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (7015949, 1), (8830484406072885598199159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP7.primeP7015949
  · exact FacP26.primeP8830484406072885598199159

private theorem hprime_8059 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (439, 1), (584640033573006568677962355883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP439
  · exact FacP28.primeP584640033573006568677962355883

private theorem hprime_8060 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (444123203, 1), (3114074683, 1), (1298788236796961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP444123203
  · exact FacP12.primeP3114074683
  · exact FacP19.primeP1298788236796961

private theorem hprime_8061 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (157, 1), (4481, 1), (9234212397149, 1), (13946540322269, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP4481
  · exact FacP16.primeP9234212397149
  · exact FacP17.primeP13946540322269

private theorem hprime_8062 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (3977209, 1), (15152311, 1), (488533673260243151, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP7.primeP3977209
  · exact FacP8.primeP15152311
  · exact FacP21.primeP488533673260243151

private theorem hprime_8063 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (751, 1), (43541606239, 1), (54917464935909311231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP751
  · exact FacP14.primeP43541606239
  · exact FacP22.primeP54917464935909311231

private theorem hprime_8064 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1285111, 1), (144840803, 1), (9647094555249832573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1285111
  · exact FacP10.primeP144840803
  · exact FacP22.primeP9647094555249832573

private theorem hprime_8065 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (67, 1), (131, 1), (281, 1), (101627, 1), (13001609984186413441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP131
  · exact FacP0.primeP281
  · exact FacP3.primeP101627
  · exact FacP22.primeP13001609984186413441

private theorem hprime_8066 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (2207836008979, 1), (1811216382975073829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP16.primeP2207836008979
  · exact FacP21.primeP1811216382975073829

private theorem hprime_8067 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1795123226618478435105783925221659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1795123226618478435105783925221659

private theorem hprime_8068 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (256435637529181312581205730910337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP256435637529181312581205730910337

private theorem hprime_8069 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (5938327, 1), (10423303661553735211282183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP7.primeP5938327
  · exact FacP26.primeP10423303661553735211282183

private theorem hprime_8070 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (4027, 1), (3215732434841, 1), (382418628790507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP0.primeP4027
  · exact FacP16.primeP3215732434841
  · exact FacP18.primeP382418628790507

private theorem hprime_8071 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (303431, 1), (1629983, 1), (3628940573196950083843, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP303431
  · exact FacP6.primeP1629983
  · exact FacP24.primeP3628940573196950083843

private theorem hprime_8072 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (1217, 1), (283541, 1), (17306061301, 1), (597443262929, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP503
  · exact FacP0.primeP1217
  · exact FacP4.primeP283541
  · exact FacP13.primeP17306061301
  · exact FacP15.primeP597443262929

private theorem hprime_8073 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (51157, 1), (4546049413, 1), (593553664097888173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP51157
  · exact FacP12.primeP4546049413
  · exact FacP21.primeP593553664097888173

private theorem hprime_8074 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (326951, 1), (372971, 1), (203165437, 1), (1081019242201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP4.primeP326951
  · exact FacP4.primeP372971
  · exact FacP10.primeP203165437
  · exact FacP15.primeP1081019242201

private theorem hprime_8075 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1793685103660177357990364407266389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1793685103660177357990364407266389

private theorem hprime_8076 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (3697, 1), (694044349, 1), (6185157205649028151, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP3697
  · exact FacP11.primeP694044349
  · exact FacP22.primeP6185157205649028151

private theorem hprime_8077 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (214243, 1), (464171, 1), (783986781735689546431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP4.primeP214243
  · exact FacP5.primeP464171
  · exact FacP23.primeP783986781735689546431

private theorem hprime_8078 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1792947828252011527268032852968589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1792947828252011527268032852968589

private theorem hprime_8079 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (53, 1), (433501, 1), (12055003820971698780708113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP433501
  · exact FacP26.primeP12055003820971698780708113

private theorem hprime_8080 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (67157, 1), (249404951653305378076693741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP3.primeP67157
  · exact FacP26.primeP249404951653305378076693741

private theorem hprime_8081 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3313, 1), (540918592760601322731465011053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3313
  · exact FacP28.primeP540918592760601322731465011053

private theorem hprime_8082 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3907, 1), (394139641944777170980407572987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3907
  · exact FacP28.primeP394139641944777170980407572987

private theorem hprime_8083 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (3606917, 1), (17129973162594878472497063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP7.primeP3606917
  · exact FacP26.primeP17129973162594878472497063

private theorem hprime_8084 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (790493069, 1), (2266133973314182352872411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP790493069
  · exact FacP25.primeP2266133973314182352872411

private theorem hprime_8085 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (18650661443217857, 1), (96044288732769227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP20.primeP18650661443217857
  · exact FacP20.primeP96044288732769227

private theorem hprime_8086 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (12553, 1), (6581963, 1), (1667568699777481225477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP12553
  · exact FacP7.primeP6581963
  · exact FacP23.primeP1667568699777481225477

private theorem hprime_8087 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (448927, 1), (1211820857483, 1), (143107698788413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP5.primeP448927
  · exact FacP15.primeP1211820857483
  · exact FacP18.primeP143107698788413

private theorem hprime_8088 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (2614263332323576193132670507551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP28.primeP2614263332323576193132670507551

private theorem hprime_8089 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (619, 1), (7775450747573, 1), (53141904329307371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP619
  · exact FacP16.primeP7775450747573
  · exact FacP20.primeP53141904329307371

private theorem hprime_8090 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (5442787171, 1), (19346423354711123173787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP12.primeP5442787171
  · exact FacP24.primeP19346423354711123173787

private theorem hprime_8091 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (36721, 1), (41930578844256108479973842479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP36721
  · exact FacP28.primeP41930578844256108479973842479

private theorem hprime_8092 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (22114618911467, 1), (80915299653738745127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP22114618911467
  · exact FacP22.primeP80915299653738745127

private theorem hprime_8093 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (89, 1), (359, 1), (811, 1), (3433, 1), (78554989, 1), (13476490475533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP359
  · exact FacP0.primeP811
  · exact FacP0.primeP3433
  · exact FacP9.primeP78554989
  · exact FacP17.primeP13476490475533

private theorem hprime_8094 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (599, 1), (356351, 1), (2580857, 1), (84488849, 1), (114052501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP0.primeP599
  · exact FacP4.primeP356351
  · exact FacP6.primeP2580857
  · exact FacP9.primeP84488849
  · exact FacP10.primeP114052501

private theorem hprime_8095 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (57690868278566459475951695472289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP57690868278566459475951695472289

private theorem hprime_8096 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3914015821801, 1), (456860501766909132689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP3914015821801
  · exact FacP23.primeP456860501766909132689

private theorem hprime_8097 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2330123, 1), (13368378809, 1), (57381219608657227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2330123
  · exact FacP13.primeP13368378809
  · exact FacP20.primeP57381219608657227

private theorem hprime_8098 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (213768743, 1), (36020519033, 1), (232126248474761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP213768743
  · exact FacP13.primeP36020519033
  · exact FacP18.primeP232126248474761

private theorem hprime_8099 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (38728307837, 1), (507143220086953299677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP38728307837
  · exact FacP23.primeP507143220086953299677

private theorem hprime_8100 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5399, 1), (1140749, 1), (16065095317, 1), (18059531983117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5399
  · exact FacP6.primeP1140749
  · exact FacP13.primeP16065095317
  · exact FacP17.primeP18059531983117

private theorem hprime_8101 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (139, 1), (5711, 1), (769596659252069969382564743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP139
  · exact FacP0.primeP5711
  · exact FacP27.primeP769596659252069969382564743

private theorem hprime_8102 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1984242745657, 1), (900196712252064277087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP1984242745657
  · exact FacP23.primeP900196712252064277087

private theorem hprime_8103 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (509548993, 1), (3505253567876725848200713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP509548993
  · exact FacP25.primeP3505253567876725848200713

private theorem hprime_8104 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (505459, 1), (169454118377, 1), (137198474973733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP5.primeP505459
  · exact FacP14.primeP169454118377
  · exact FacP18.primeP137198474973733

private theorem hprime_8105 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 2), (61, 2), (4231, 1), (6491801551, 1), (47095892822309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP4231
  · exact FacP12.primeP6491801551
  · exact FacP17.primeP47095892822309

private theorem hprime_8106 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (383, 1), (202695723206418241918676729851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP28.primeP202695723206418241918676729851

private theorem hprime_8107 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (15073, 1), (1462668077137, 1), (69823806987603659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP15073
  · exact FacP15.primeP1462668077137
  · exact FacP20.primeP69823806987603659

private theorem hprime_8108 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (59167, 1), (306931392997, 1), (98303687746098811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP59167
  · exact FacP15.primeP306931392997
  · exact FacP20.primeP98303687746098811

private theorem hprime_8109 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1439, 1), (72970137269350092341066407103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP1439
  · exact FacP28.primeP72970137269350092341066407103

private theorem hprime_8110 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (29256785623806234627044989774399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP29.primeP29256785623806234627044989774399

private theorem hprime_8111 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1784553600563060594758540566022309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1784553600563060594758540566022309

private theorem hprime_8112 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (557, 1), (110464493642966498267586226513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP28.primeP110464493642966498267586226513

private theorem hprime_8113 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (719, 1), (4199303, 1), (590927221206999412318937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP719
  · exact FacP7.primeP4199303
  · exact FacP25.primeP590927221206999412318937

private theorem hprime_8114 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1539288762190379665129532491755389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1539288762190379665129532491755389

private theorem hprime_8115 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (227, 1), (94947299, 1), (428891527223579915531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP0.primeP227
  · exact FacP9.primeP94947299
  · exact FacP23.primeP428891527223579915531

private theorem hprime_8116 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1784002039267545441003458371313359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1784002039267545441003458371313359

private theorem hprime_8117 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6829, 1), (208317767558137, 1), (1253886466605943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6829
  · exact FacP18.primeP208317767558137
  · exact FacP19.primeP1253886466605943

private theorem hprime_8118 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (863, 1), (17497, 1), (118129482562565903101885999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP863
  · exact FacP1.primeP17497
  · exact FacP26.primeP118129482562565903101885999

private theorem hprime_8119 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (607043333251, 1), (48164765526445040219, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP15.primeP607043333251
  · exact FacP22.primeP48164765526445040219

private theorem hprime_8120 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (351423959, 1), (5073566103311888829626401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP351423959
  · exact FacP26.primeP5073566103311888829626401

private theorem hprime_8121 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (43, 1), (53, 1), (1429662313149880978712462256347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP28.primeP1429662313149880978712462256347

private theorem hprime_8122 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (83, 1), (170921, 1), (311787486075029380427471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP4.primeP170921
  · exact FacP25.primeP311787486075029380427471

private theorem hprime_8123 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (306689, 1), (5811580679065223456816450381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP306689
  · exact FacP27.primeP5811580679065223456816450381

private theorem hprime_8124 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10344163339, 1), (172279822130840447941301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP10344163339
  · exact FacP25.primeP172279822130840447941301

private theorem hprime_8125 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (367, 1), (4854731369912534846291999835127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP29.primeP4854731369912534846291999835127

private theorem hprime_8126 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (2644177, 1), (13058701, 1), (128029146564766669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP6.primeP2644177
  · exact FacP8.primeP13058701
  · exact FacP20.primeP128029146564766669

private theorem hprime_8127 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1781429213751424466148535149370259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1781429213751424466148535149370259

private theorem hprime_8128 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (20249, 1), (2777993, 1), (161480279179, 1), (196108508413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP20249
  · exact FacP6.primeP2777993
  · exact FacP14.primeP161480279179
  · exact FacP14.primeP196108508413

private theorem hprime_8129 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (53, 1), (2417, 1), (88340267, 1), (21336814560814131641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP2417
  · exact FacP9.primeP88340267
  · exact FacP22.primeP21336814560814131641

private theorem hprime_8130 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (263, 1), (294341885551254968926198312111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP28.primeP294341885551254968926198312111

private theorem hprime_8131 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (197, 1), (439, 1), (51829, 1), (164267, 1), (298594242222429473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP439
  · exact FacP2.primeP51829
  · exact FacP4.primeP164267
  · exact FacP21.primeP298594242222429473

private theorem hprime_8132 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (31783216019299259, 1), (56014694721192901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP20.primeP31783216019299259
  · exact FacP20.primeP56014694721192901

private theorem hprime_8133 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (3257, 1), (53932861439, 1), (533393980983933557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP3257
  · exact FacP14.primeP53932861439
  · exact FacP21.primeP533393980983933557

private theorem hprime_8134 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (601, 1), (21383, 1), (10655370417606588241291271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP601
  · exact FacP1.primeP21383
  · exact FacP26.primeP10655370417606588241291271

private theorem hprime_8135 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (98627, 1), (13594193, 1), (189670049331748611407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP98627
  · exact FacP8.primeP13594193
  · exact FacP23.primeP189670049331748611407

private theorem hprime_8136 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (229, 1), (10639, 1), (20483, 1), (6372647, 1), (105602855069123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP1.primeP10639
  · exact FacP1.primeP20483
  · exact FacP7.primeP6372647
  · exact FacP17.primeP105602855069123

private theorem hprime_8137 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61050421, 1), (29154367495514439587251859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP61050421
  · exact FacP26.primeP29154367495514439587251859

private theorem hprime_8138 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (111623, 1), (1226426359301090876888232841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP111623
  · exact FacP27.primeP1226426359301090876888232841

private theorem hprime_8139 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (293603, 1), (55578305897, 1), (570968925606769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP4.primeP293603
  · exact FacP14.primeP55578305897
  · exact FacP18.primeP570968925606769

private theorem hprime_8140 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (566280499, 1), (18238798363992197483489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP11.primeP566280499
  · exact FacP24.primeP18238798363992197483489

private theorem hprime_8141 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (491, 1), (3280795013129, 1), (18104883510433471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP491
  · exact FacP16.primeP3280795013129
  · exact FacP20.primeP18104883510433471

private theorem hprime_8142 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1789, 1), (335109059, 1), (2829326593, 1), (36165927437, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP1789
  · exact FacP10.primeP335109059
  · exact FacP12.primeP2829326593
  · exact FacP13.primeP36165927437

private theorem hprime_8143 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (919, 1), (294111437, 1), (286133134899932776031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP919
  · exact FacP10.primeP294111437
  · exact FacP23.primeP286133134899932776031

private theorem hprime_8144 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (111791, 1), (1847800937, 1), (8610621467206055027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP111791
  · exact FacP12.primeP1847800937
  · exact FacP22.primeP8610621467206055027

private theorem hprime_8145 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (1637, 1), (160621, 1), (228311177, 1), (262193530776857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP1637
  · exact FacP3.primeP160621
  · exact FacP10.primeP228311177
  · exact FacP18.primeP262193530776857

private theorem hprime_8146 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6317, 1), (8582375381, 1), (32800429295176231207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6317
  · exact FacP13.primeP8582375381
  · exact FacP22.primeP32800429295176231207

private theorem hprime_8147 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (419, 1), (5527, 1), (46415263, 1), (870651084641871919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP419
  · exact FacP0.primeP5527
  · exact FacP9.primeP46415263
  · exact FacP21.primeP870651084641871919

private theorem hprime_8148 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (16231, 1), (381559, 1), (180834944737, 1), (1587617272433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP16231
  · exact FacP4.primeP381559
  · exact FacP14.primeP180834944737
  · exact FacP15.primeP1587617272433

private theorem hprime_8149 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1283, 1), (753023, 1), (1840235299713018622595471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1283
  · exact FacP5.primeP753023
  · exact FacP25.primeP1840235299713018622595471

private theorem hprime_8150 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1559, 1), (1140295231544901333012112272071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1559
  · exact FacP28.primeP1140295231544901333012112272071

private theorem hprime_8151 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (5175721, 1), (11842183875994199045428351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP7.primeP5175721
  · exact FacP26.primeP11842183875994199045428351

private theorem hprime_8152 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (6416570228275126270990120444267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP29.primeP6416570228275126270990120444267

private theorem hprime_8153 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (15807709, 1), (399939232477, 1), (1295300006339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP8.primeP15807709
  · exact FacP15.primeP399939232477
  · exact FacP15.primeP1295300006339

private theorem hprime_8154 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1538708212627024605388320847626259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1538708212627024605388320847626259

private theorem hprime_8155 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (1272748051, 1), (4142028428160124562297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP11.primeP1272748051
  · exact FacP24.primeP4142028428160124562297

private theorem hprime_8156 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (2822933, 1), (2747752462478310556942787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP6.primeP2822933
  · exact FacP25.primeP2747752462478310556942787

private theorem hprime_8157 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 2), (487, 1), (3621532890435862678971345421, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP487
  · exact FacP27.primeP3621532890435862678971345421

private theorem hprime_8158 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (445537, 1), (51542891577216439110249991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP5.primeP445537
  · exact FacP26.primeP51542891577216439110249991

private theorem hprime_8159 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (32038470979, 1), (72630657228727921007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP13.primeP32038470979
  · exact FacP22.primeP72630657228727921007

private theorem hprime_8160 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2230650680303, 1), (795849400781396228653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP2230650680303
  · exact FacP23.primeP795849400781396228653

private theorem hprime_8161 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (118037, 1), (2371961, 1), (6112689288868960573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP3.primeP118037
  · exact FacP6.primeP2371961
  · exact FacP22.primeP6112689288868960573

private theorem hprime_8162 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (3919, 1), (19489, 1), (566886137924466966230489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP3919
  · exact FacP1.primeP19489
  · exact FacP25.primeP566886137924466966230489

private theorem hprime_8163 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2878867, 1), (616614791780856146345313767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP2878867
  · exact FacP27.primeP616614791780856146345313767

private theorem hprime_8164 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (367, 1), (252913, 1), (34832617, 1), (32295748223343911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP4.primeP252913
  · exact FacP9.primeP34832617
  · exact FacP20.primeP32295748223343911

private theorem hprime_8165 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (183037, 1), (1385131252823917717531514951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP183037
  · exact FacP27.primeP1385131252823917717531514951

private theorem hprime_8166 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (102611, 1), (10753343, 1), (84648426440732541007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP3.primeP102611
  · exact FacP8.primeP10753343
  · exact FacP22.primeP84648426440732541007

private theorem hprime_8167 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (981330145246751, 1), (1808139553574933389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP981330145246751
  · exact FacP21.primeP1808139553574933389

private theorem hprime_8168 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (156679, 1), (3703766162939, 1), (5262253039249, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP3.primeP156679
  · exact FacP16.primeP3703766162939
  · exact FacP16.primeP5262253039249

private theorem hprime_8169 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (13337, 1), (713149, 1), (186521062025727131844853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP13337
  · exact FacP5.primeP713149
  · exact FacP25.primeP186521062025727131844853

private theorem hprime_8170 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1538469194633538161758470227668109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1538469194633538161758470227668109

private theorem hprime_8171 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9730427789, 1), (182267276489541213491681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP9730427789
  · exact FacP25.primeP182267276489541213491681

private theorem hprime_8172 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (67, 1), (2593, 1), (5281, 1), (99044849, 1), (89934969468893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP2593
  · exact FacP0.primeP5281
  · exact FacP9.primeP99044849
  · exact FacP17.primeP89934969468893

private theorem hprime_8173 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (228139, 1), (3685501, 1), (301270602381812466833, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP228139
  · exact FacP7.primeP3685501
  · exact FacP23.primeP301270602381812466833

private theorem hprime_8174 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4933, 1), (6589932040177, 1), (54531955120218029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4933
  · exact FacP16.primeP6589932040177
  · exact FacP20.primeP54531955120218029

private theorem hprime_8175 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (307, 1), (8240093, 1), (24162824275371467742521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP7.primeP8240093
  · exact FacP24.primeP24162824275371467742521

private theorem hprime_8176 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (253200328067446511055670722620177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP253200328067446511055670722620177

private theorem hprime_8177 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (7503211, 1), (3872285316870046395728029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP7.primeP7503211
  · exact FacP25.primeP3872285316870046395728029

private theorem hprime_8178 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (859, 1), (734260520359, 1), (41937183396709507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP859
  · exact FacP15.primeP734260520359
  · exact FacP20.primeP41937183396709507

private theorem hprime_8179 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (439, 1), (743, 1), (294981161627, 1), (18417635137454471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP439
  · exact FacP0.primeP743
  · exact FacP15.primeP294981161627
  · exact FacP20.primeP18417635137454471

private theorem hprime_8180 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (349, 1), (631, 1), (1019, 1), (1128001209427446057966917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP0.primeP631
  · exact FacP0.primeP1019
  · exact FacP25.primeP1128001209427446057966917

private theorem hprime_8181 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (197, 1), (2099, 1), (317104157, 1), (1675916324789497837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP2099
  · exact FacP10.primeP317104157
  · exact FacP21.primeP1675916324789497837

private theorem hprime_8182 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (311, 1), (27409, 1), (394309872704504897773933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP1.primeP27409
  · exact FacP25.primeP394309872704504897773933

private theorem hprime_8183 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (18679, 1), (1554502556680755474000821461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP1.primeP18679
  · exact FacP27.primeP1554502556680755474000821461

private theorem hprime_8184 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (479, 1), (262127, 1), (12863209123, 1), (156658263345253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP479
  · exact FacP4.primeP262127
  · exact FacP13.primeP12863209123
  · exact FacP18.primeP156658263345253

private theorem hprime_8185 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (191, 1), (24595986604503551563174147577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP28.primeP24595986604503551563174147577

private theorem hprime_8186 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (743, 1), (35575285862251063598860387789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP743
  · exact FacP28.primeP35575285862251063598860387789

private theorem hprime_8187 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (2447933, 1), (6521089, 1), (2263963022882764543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2447933
  · exact FacP7.primeP6521089
  · exact FacP21.primeP2263963022882764543

private theorem hprime_8188 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (381481, 1), (70683727813, 1), (1601636392658333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP4.primeP381481
  · exact FacP14.primeP70683727813
  · exact FacP19.primeP1601636392658333

private theorem hprime_8189 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (241, 1), (1277, 1), (1321, 1), (38535508529884290413369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP241
  · exact FacP0.primeP1277
  · exact FacP0.primeP1321
  · exact FacP24.primeP38535508529884290413369

private theorem hprime_8190 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (33472095197, 1), (4067982890451479304419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP33472095197
  · exact FacP24.primeP4067982890451479304419

private theorem hprime_8191 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (107, 1), (191, 1), (670711, 1), (7043401, 1), (9239295388935233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP107
  · exact FacP0.primeP191
  · exact FacP5.primeP670711
  · exact FacP7.primeP7043401
  · exact FacP19.primeP9239295388935233

private theorem hprime_8192 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (157, 1), (467813, 1), (1853417480870384599265533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP5.primeP467813
  · exact FacP25.primeP1853417480870384599265533

private theorem hprime_8193 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (24133712189, 1), (1044789525733071537191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP13.primeP24133712189
  · exact FacP23.primeP1044789525733071537191

private theorem hprime_8194 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (252760740840411722957597944957337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP252760740840411722957597944957337

private theorem hprime_8195 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (16661, 1), (106171444024640429869059061949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP16661
  · exact FacP28.primeP106171444024640429869059061949

private theorem hprime_8196 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (495433, 1), (718154013503, 1), (216130225177067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP5.primeP495433
  · exact FacP15.primeP718154013503
  · exact FacP18.primeP216130225177067

private theorem hprime_8197 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (107, 1), (22343, 1), (1002017, 1), (17169556498227572489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP1.primeP22343
  · exact FacP5.primeP1002017
  · exact FacP22.primeP17169556498227572489

private theorem hprime_8198 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (76861923207023536567904890093043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP76861923207023536567904890093043

private theorem hprime_8199 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (103976743273824089166190932084617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP103976743273824089166190932084617

private theorem hprime_8200 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (151, 1), (1373, 1), (14197, 1), (5509187966652476205521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP151
  · exact FacP0.primeP1373
  · exact FacP1.primeP14197
  · exact FacP24.primeP5509187966652476205521

private theorem hprime_8201 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3209, 1), (550781628075759355144987892521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3209
  · exact FacP28.primeP550781628075759355144987892521

private theorem hprime_8202 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (38216510777, 1), (46239932705052091015567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP38216510777
  · exact FacP24.primeP46239932705052091015567

private theorem hprime_8203 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3329, 1), (19619219, 1), (27053767169345312609959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3329
  · exact FacP8.primeP19619219
  · exact FacP24.primeP27053767169345312609959

private theorem hprime_8204 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (5209, 1), (11376163492171, 1), (1028130152675489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP5209
  · exact FacP16.primeP11376163492171
  · exact FacP18.primeP1028130152675489

private theorem hprime_8205 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (26407, 1), (66902328563037988945117664777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP26407
  · exact FacP28.primeP66902328563037988945117664777

private theorem hprime_8206 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (51949, 1), (390083, 1), (22885354014204571520003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP51949
  · exact FacP4.primeP390083
  · exact FacP24.primeP22885354014204571520003

private theorem hprime_8207 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (983, 1), (1797131256197965029041989058023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP983
  · exact FacP28.primeP1797131256197965029041989058023

private theorem hprime_8208 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (192667, 1), (47913574067, 1), (14714453831171837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP192667
  · exact FacP14.primeP47913574067
  · exact FacP19.primeP14714453831171837

private theorem hprime_8209 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (31, 1), (53, 1), (149, 1), (6311, 1), (86243, 1), (118033, 1), (276839, 1), (438597989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP6311
  · exact FacP3.primeP86243
  · exact FacP3.primeP118033
  · exact FacP4.primeP276839
  · exact FacP11.primeP438597989

private theorem hprime_8210 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (415651, 1), (10803363134393, 1), (13555191140347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP5.primeP415651
  · exact FacP16.primeP10803363134393
  · exact FacP17.primeP13555191140347

private theorem hprime_8211 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (18757, 1), (2402231497, 1), (471963186656408177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP1.primeP18757
  · exact FacP12.primeP2402231497
  · exact FacP21.primeP471963186656408177

private theorem hprime_8212 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7297, 1), (241871173252034923293691400447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7297
  · exact FacP28.primeP241871173252034923293691400447

private theorem hprime_8213 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (141368967239, 1), (4945270237779498001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP14.primeP141368967239
  · exact FacP22.primeP4945270237779498001

private theorem hprime_8214 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (298711381168393, 1), (29102255842959841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP18.primeP298711381168393
  · exact FacP20.primeP29102255842959841

private theorem hprime_8215 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (33290291141752390280234955446053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP33290291141752390280234955446053

private theorem hprime_8216 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (162595819, 1), (1402741591, 1), (68455755954857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP10.primeP162595819
  · exact FacP11.primeP1402741591
  · exact FacP17.primeP68455755954857

private theorem hprime_8217 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (3079, 1), (3118697, 1), (1381382493054477780821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP3079
  · exact FacP7.primeP3118697
  · exact FacP23.primeP1381382493054477780821

private theorem hprime_8218 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1091, 1), (2203, 1), (3042913, 1), (11018951, 1), (21888974654461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1091
  · exact FacP0.primeP2203
  · exact FacP7.primeP3042913
  · exact FacP8.primeP11018951
  · exact FacP17.primeP21888974654461

private theorem hprime_8219 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (18947, 1), (20719, 1), (26606831759, 1), (168864374114197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP18947
  · exact FacP1.primeP20719
  · exact FacP13.primeP26606831759
  · exact FacP18.primeP168864374114197

private theorem hprime_8220 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (218651, 1), (62833259231, 1), (128377935146813489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP218651
  · exact FacP14.primeP62833259231
  · exact FacP20.primeP128377935146813489

private theorem hprime_8221 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (67, 1), (41269, 1), (27731786691215341390191391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP2.primeP41269
  · exact FacP26.primeP27731786691215341390191391

private theorem hprime_8222 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (31837879, 1), (7912564344391391434104613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP31837879
  · exact FacP26.primeP7912564344391391434104613

private theorem hprime_8223 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (832022199114209, 1), (68361061326139991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP18.primeP832022199114209
  · exact FacP20.primeP68361061326139991

private theorem hprime_8224 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (53020054346843886047250212325341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP53020054346843886047250212325341

private theorem hprime_8225 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (571, 1), (7970659187, 1), (387341493350195206607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP571
  · exact FacP12.primeP7970659187
  · exact FacP23.primeP387341493350195206607

private theorem hprime_8226 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1621, 1), (26820831835111, 1), (40544607004928189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1621
  · exact FacP17.primeP26820831835111
  · exact FacP20.primeP40544607004928189

private theorem hprime_8227 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (103684161007688250644340129214777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP103684161007688250644340129214777

private theorem hprime_8228 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (252210253, 1), (68131384037, 1), (12782639350057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP252210253
  · exact FacP14.primeP68131384037
  · exact FacP16.primeP12782639350057

private theorem hprime_8229 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (83243, 1), (187277, 1), (423481, 1), (11190383, 1), (66071933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP3.primeP83243
  · exact FacP4.primeP187277
  · exact FacP5.primeP423481
  · exact FacP8.primeP11190383
  · exact FacP9.primeP66071933

private theorem hprime_8230 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1493, 1), (38071917863450125239045150073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1493
  · exact FacP28.primeP38071917863450125239045150073

private theorem hprime_8231 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (3574055765843743100907114855163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP3574055765843743100907114855163

private theorem hprime_8232 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (383, 1), (44531, 1), (56519, 1), (37301771128614775043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP2.primeP44531
  · exact FacP2.primeP56519
  · exact FacP22.primeP37301771128614775043

private theorem hprime_8233 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (15289, 1), (16831, 1), (452329, 1), (30133273, 1), (38633768101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP15289
  · exact FacP1.primeP16831
  · exact FacP5.primeP452329
  · exact FacP9.primeP30133273
  · exact FacP13.primeP38633768101

private theorem hprime_8234 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (991, 1), (2633, 1), (34211, 1), (21608406481, 1), (913187827333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP991
  · exact FacP0.primeP2633
  · exact FacP2.primeP34211
  · exact FacP13.primeP21608406481
  · exact FacP15.primeP913187827333

private theorem hprime_8235 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1761351823543205414458118583657259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1761351823543205414458118583657259

private theorem hprime_8236 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (2339, 1), (4051, 1), (22907, 1), (27136334582209039717, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP2339
  · exact FacP0.primeP4051
  · exact FacP1.primeP22907
  · exact FacP22.primeP27136334582209039717

private theorem hprime_8237 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4003, 1), (11867, 1), (121007, 1), (306319013724772926187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4003
  · exact FacP1.primeP11867
  · exact FacP3.primeP121007
  · exact FacP23.primeP306319013724772926187

private theorem hprime_8238 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1115449, 1), (1578462374600403712810964911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1115449
  · exact FacP27.primeP1578462374600403712810964911

private theorem hprime_8239 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (149, 1), (407423078565109231170908924059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP28.primeP407423078565109231170908924059

private theorem hprime_8240 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (887, 1), (25956182452591, 1), (76459140594640267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP887
  · exact FacP17.primeP25956182452591
  · exact FacP20.primeP76459140594640267

private theorem hprime_8241 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (7964463420118396402702692677909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP7964463420118396402702692677909

private theorem hprime_8242 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (563, 1), (2047637, 1), (11745204151, 1), (17467998821921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP563
  · exact FacP6.primeP2047637
  · exact FacP13.primeP11745204151
  · exact FacP17.primeP17467998821921

private theorem hprime_8243 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (18661, 1), (3252016978705173892186702411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP18661
  · exact FacP27.primeP3252016978705173892186702411

private theorem hprime_8244 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (349006548879631066215524996613761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP29.primeP349006548879631066215524996613761

private theorem hprime_8245 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6444847, 1), (273041111460781246256929447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP6444847
  · exact FacP27.primeP273041111460781246256929447

private theorem hprime_8246 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (701, 1), (811, 1), (3752999, 1), (18345373, 1), (44953212967037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP701
  · exact FacP0.primeP811
  · exact FacP7.primeP3752999
  · exact FacP8.primeP18345373
  · exact FacP17.primeP44953212967037

private theorem hprime_8247 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (114197, 1), (4773479, 1), (3227660558298575688593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP114197
  · exact FacP7.primeP4773479
  · exact FacP24.primeP3227660558298575688593

private theorem hprime_8248 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (8923, 1), (349819, 1), (4237840424179837785929, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP8923
  · exact FacP4.primeP349819
  · exact FacP24.primeP4237840424179837785929

private theorem hprime_8249 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (69697, 1), (63197840135067801519305513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP3.primeP69697
  · exact FacP26.primeP63197840135067801519305513

private theorem hprime_8250 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (677, 1), (11867, 1), (762721, 1), (15463130747, 1), (18559979873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP677
  · exact FacP1.primeP11867
  · exact FacP5.primeP762721
  · exact FacP13.primeP15463130747
  · exact FacP13.primeP18559979873

private theorem hprime_8251 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (135249832529345301349517284671293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP135249832529345301349517284671293

private theorem hprime_8252 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (3524239, 1), (71264232803467210783312783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3524239
  · exact FacP26.primeP71264232803467210783312783

private theorem hprime_8253 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (3391, 1), (6248351394287, 1), (1238031546244331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP3391
  · exact FacP16.primeP6248351394287
  · exact FacP19.primeP1238031546244331

private theorem hprime_8254 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2971, 1), (591520830495069292241939382409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2971
  · exact FacP28.primeP591520830495069292241939382409

private theorem hprime_8255 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (883, 1), (78571, 1), (1732076525317, 1), (14624250468869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP883
  · exact FacP3.primeP78571
  · exact FacP15.primeP1732076525317
  · exact FacP17.primeP14624250468869

private theorem hprime_8256 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (13413381273439516361629704322639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP29.primeP13413381273439516361629704322639

private theorem hprime_8257 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (277, 1), (661, 1), (6367, 1), (1754063, 1), (5145336589836871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP277
  · exact FacP0.primeP661
  · exact FacP0.primeP6367
  · exact FacP6.primeP1754063
  · exact FacP19.primeP5145336589836871

private theorem hprime_8258 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (38543, 1), (26719283, 1), (2764613011, 1), (5185980559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP2.primeP38543
  · exact FacP8.primeP26719283
  · exact FacP12.primeP2764613011
  · exact FacP12.primeP5185980559

private theorem hprime_8259 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (205103, 1), (80053739010921619377206809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP4.primeP205103
  · exact FacP26.primeP80053739010921619377206809

private theorem hprime_8260 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (56664697956946099694861828708489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP56664697956946099694861828708489

private theorem hprime_8261 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (157, 1), (228328697311722912744074928463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP28.primeP228328697311722912744074928463

private theorem hprime_8262 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (19766092667, 1), (88864107563191374504667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP19766092667
  · exact FacP24.primeP88864107563191374504667

private theorem hprime_8263 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (117811, 1), (754577, 1), (15029579, 1), (1314516027247303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP117811
  · exact FacP5.primeP754577
  · exact FacP8.primeP15029579
  · exact FacP19.primeP1314516027247303

private theorem hprime_8264 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (113, 1), (1949, 1), (2137, 1), (6679, 1), (425533, 1), (57078378667201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP1949
  · exact FacP0.primeP2137
  · exact FacP0.primeP6679
  · exact FacP5.primeP425533
  · exact FacP17.primeP57078378667201

private theorem hprime_8265 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (151, 1), (1272913, 1), (110069540310855029501321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP151
  · exact FacP6.primeP1272913
  · exact FacP25.primeP110069540310855029501321

private theorem hprime_8266 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (16193, 1), (1326808093739, 1), (330873105042811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP1.primeP16193
  · exact FacP15.primeP1326808093739
  · exact FacP18.primeP330873105042811

private theorem hprime_8267 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1092241, 1), (1607456703911702859385604279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1092241
  · exact FacP27.primeP1607456703911702859385604279

private theorem hprime_8268 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (14051, 1), (33347, 1), (105065227, 1), (327162215863459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP1.primeP14051
  · exact FacP2.primeP33347
  · exact FacP9.primeP105065227
  · exact FacP18.primeP327162215863459

private theorem hprime_8269 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (39676517, 1), (3006397703, 1), (2101838189878627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP39676517
  · exact FacP12.primeP3006397703
  · exact FacP19.primeP2101838189878627

private theorem hprime_8270 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1754964217700420769051761524767509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1754964217700420769051761524767509

private theorem hprime_8271 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (56591752444071791872507721798389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP56591752444071791872507721798389

private theorem hprime_8272 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (9151931, 1), (579115354034308335215449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP8.primeP9151931
  · exact FacP25.primeP579115354034308335215449

private theorem hprime_8273 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (23, 1), (53, 1), (4481, 1), (2162191, 1), (11595109, 1), (1734044509079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP4481
  · exact FacP6.primeP2162191
  · exact FacP8.primeP11595109
  · exact FacP15.primeP1734044509079

private theorem hprime_8274 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (924894023, 1), (4776259647455213481169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP397
  · exact FacP11.primeP924894023
  · exact FacP24.primeP4776259647455213481169

private theorem hprime_8275 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (311, 1), (2237, 1), (68521, 1), (207769, 1), (2220457, 1), (4689644977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP0.primeP2237
  · exact FacP3.primeP68521
  · exact FacP4.primeP207769
  · exact FacP6.primeP2220457
  · exact FacP12.primeP4689644977

private theorem hprime_8276 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (31, 1), (53, 1), (334611944053364803894688625301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP28.primeP334611944053364803894688625301

private theorem hprime_8277 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (5501, 1), (7649, 1), (45361, 1), (507643607, 1), (42072412531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP5501
  · exact FacP0.primeP7649
  · exact FacP2.primeP45361
  · exact FacP11.primeP507643607
  · exact FacP13.primeP42072412531

private theorem hprime_8278 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (33071261369480939498522288424553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP33071261369480939498522288424553

private theorem hprime_8279 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (23, 2), (41, 2), (53, 1), (241, 1), (68726017666765568413679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP24.primeP68726017666765568413679

private theorem hprime_8280 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (907, 1), (52553, 1), (2440631750393, 1), (15062050888853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP907
  · exact FacP2.primeP52553
  · exact FacP16.primeP2440631750393
  · exact FacP17.primeP15062050888853

private theorem hprime_8281 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (863, 1), (511591, 1), (29775939971, 1), (1605816219011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP863
  · exact FacP5.primeP511591
  · exact FacP13.primeP29775939971
  · exact FacP15.primeP1605816219011

private theorem hprime_8282 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (733, 1), (18246887818830325609255374943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP733
  · exact FacP27.primeP18246887818830325609255374943

private theorem hprime_8283 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6277, 1), (9704939, 1), (5463609149, 1), (5263301155997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6277
  · exact FacP8.primeP9704939
  · exact FacP12.primeP5463609149
  · exact FacP16.primeP5263301155997

private theorem hprime_8284 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (92195795529775359509989571648281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP92195795529775359509989571648281

private theorem hprime_8285 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (3011, 1), (3803, 1), (21853477902616450231998839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3011
  · exact FacP0.primeP3803
  · exact FacP26.primeP21853477902616450231998839

private theorem hprime_8286 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (106271861411, 1), (16481329076631198314069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP106271861411
  · exact FacP24.primeP16481329076631198314069

private theorem hprime_8287 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 2), (227, 1), (8560462993376323056703925957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP27.primeP8560462993376323056703925957

private theorem hprime_8288 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (132851, 1), (4089289, 1), (3222546028511759791081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP132851
  · exact FacP7.primeP4089289
  · exact FacP24.primeP3222546028511759791081

private theorem hprime_8289 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (54517, 1), (32111584893546447843203874067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP54517
  · exact FacP28.primeP32111584893546447843203874067

private theorem hprime_8290 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (151, 1), (130253857222714250779595566201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP151
  · exact FacP28.primeP130253857222714250779595566201

private theorem hprime_8291 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (2901016211, 1), (798518359613305362214637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP12.primeP2901016211
  · exact FacP25.primeP798518359613305362214637

private theorem hprime_8292 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (182164987, 1), (110966400817, 1), (86585849467841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP182164987
  · exact FacP14.primeP110966400817
  · exact FacP17.primeP86585849467841

private theorem hprime_8293 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (191, 1), (4603, 1), (672923707, 1), (422608286202116317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP4603
  · exact FacP11.primeP672923707
  · exact FacP21.primeP422608286202116317

private theorem hprime_8294 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2557, 1), (1887341, 1), (18510357109, 1), (19591254446333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2557
  · exact FacP6.primeP1887341
  · exact FacP13.primeP18510357109
  · exact FacP17.primeP19591254446333

private theorem hprime_8295 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (4639, 1), (193871, 1), (5510405192498680760437, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP0.primeP4639
  · exact FacP4.primeP193871
  · exact FacP24.primeP5510405192498680760437

private theorem hprime_8296 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (1033, 1), (3752755159, 1), (9209579305107950213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1033
  · exact FacP12.primeP3752755159
  · exact FacP22.primeP9209579305107950213

private theorem hprime_8297 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (14633238267187, 1), (4122208024452754433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP17.primeP14633238267187
  · exact FacP21.primeP4122208024452754433

private theorem hprime_8298 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (809383, 1), (97291979, 1), (207582232058598191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP5.primeP809383
  · exact FacP9.primeP97291979
  · exact FacP20.primeP207582232058598191

private theorem hprime_8299 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (631, 1), (1187, 1), (220624297, 1), (364938276064867949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP631
  · exact FacP0.primeP1187
  · exact FacP10.primeP220624297
  · exact FacP21.primeP364938276064867949

private theorem hprime_8300 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (311, 1), (724553, 1), (10049834539, 1), (110308527786371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP5.primeP724553
  · exact FacP13.primeP10049834539
  · exact FacP18.primeP110308527786371

private theorem hprime_8301 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (439, 1), (1752932569, 1), (2271927812249312983399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP439
  · exact FacP11.primeP1752932569
  · exact FacP23.primeP2271927812249312983399

private theorem hprime_8302 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (249730718923254894624482667635227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP249730718923254894624482667635227

private theorem hprime_8303 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (1849051, 1), (48407683, 1), (51526594781287487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP6.primeP1849051
  · exact FacP9.primeP48407683
  · exact FacP20.primeP51526594781287487

private theorem hprime_8304 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (45388037, 1), (1327850637292300157175283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP9.primeP45388037
  · exact FacP25.primeP1327850637292300157175283

private theorem hprime_8305 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (1667, 1), (10274436488423, 1), (4436495520901463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP1667
  · exact FacP16.primeP10274436488423
  · exact FacP19.primeP4436495520901463

private theorem hprime_8306 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (23537, 1), (126057288969980107769967923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP23537
  · exact FacP26.primeP126057288969980107769967923

private theorem hprime_8307 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (19, 1), (53, 1), (947, 1), (498749, 1), (1151834806929638208173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP947
  · exact FacP5.primeP498749
  · exact FacP23.primeP1151834806929638208173

private theorem hprime_8308 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1746768631644651744317778382309259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1746768631644651744317778382309259

private theorem hprime_8309 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (36334327118767189, 1), (48072883317455131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP20.primeP36334327118767189
  · exact FacP20.primeP48072883317455131

private theorem hprime_8310 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (249512389338792225171150078939487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP249512389338792225171150078939487

private theorem hprime_8311 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (229, 1), (246012284430634140892481551811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP28.primeP246012284430634140892481551811

private theorem hprime_8312 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (449, 1), (134102617998834227645621214229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP28.primeP134102617998834227645621214229

private theorem hprime_8313 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1746041063385653109284352459345859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1746041063385653109284352459345859

private theorem hprime_8314 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1879, 1), (2260331, 1), (24180791908258853361383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP1879
  · exact FacP6.primeP2260331
  · exact FacP24.primeP24180791908258853361383

private theorem hprime_8315 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (15731, 1), (3367276718542123509850560691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP15731
  · exact FacP27.primeP3367276718542123509850560691

private theorem hprime_8316 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1367, 1), (42719, 1), (2690047, 1), (55368791, 1), (10562108591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP1367
  · exact FacP2.primeP42719
  · exact FacP6.primeP2690047
  · exact FacP9.primeP55368791
  · exact FacP13.primeP10562108591

private theorem hprime_8317 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1699, 1), (7717153, 1), (1413843077, 1), (94152278541931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1699
  · exact FacP7.primeP7717153
  · exact FacP11.primeP1413843077
  · exact FacP17.primeP94152278541931

private theorem hprime_8318 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (43, 1), (53, 2), (109387518751419613262936794853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP28.primeP109387518751419613262936794853

private theorem hprime_8319 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (49485467365259, 1), (5030157763973459279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP17.primeP49485467365259
  · exact FacP22.primeP5030157763973459279

private theorem hprime_8320 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (7039133, 1), (8546422530832073809795477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP7.primeP7039133
  · exact FacP26.primeP8546422530832073809795477

private theorem hprime_8321 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1933, 1), (10132491727, 1), (12722542577919079447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1933
  · exact FacP13.primeP10132491727
  · exact FacP22.primeP12722542577919079447

private theorem hprime_8322 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (281, 2), (2567551411, 1), (8603042488774711529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP12.primeP2567551411
  · exact FacP22.primeP8603042488774711529

private theorem hprime_8323 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (26031005762799874827880118531917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP29.primeP26031005762799874827880118531917

private theorem hprime_8324 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (2806543, 1), (6560933923, 1), (1552124432567441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP6.primeP2806543
  · exact FacP12.primeP6560933923
  · exact FacP19.primeP1552124432567441

private theorem hprime_8325 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6871, 1), (651997, 1), (389062640087648017203107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6871
  · exact FacP5.primeP651997
  · exact FacP25.primeP389062640087648017203107

private theorem hprime_8326 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (67, 1), (5392202691479, 1), (155619587166243623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP16.primeP5392202691479
  · exact FacP20.primeP155619587166243623

private theorem hprime_8327 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (229, 1), (128351, 1), (452638899108521543595011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP229
  · exact FacP3.primeP128351
  · exact FacP25.primeP452638899108521543595011

private theorem hprime_8328 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (74219861, 1), (3354452295502371349929317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP74219861
  · exact FacP25.primeP3354452295502371349929317

private theorem hprime_8329 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4547, 1), (971153, 1), (394564954026984919536349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4547
  · exact FacP5.primeP971153
  · exact FacP25.primeP394564954026984919536349

private theorem hprime_8330 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (219943, 1), (381169, 1), (687007, 1), (495910548776921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP4.primeP219943
  · exact FacP4.primeP381169
  · exact FacP5.primeP687007
  · exact FacP18.primeP495910548776921

private theorem hprime_8331 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10159, 1), (171484871903861825533204008421, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10159
  · exact FacP28.primeP171484871903861825533204008421

private theorem hprime_8332 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5189, 1), (11093, 1), (56910710159, 1), (531757781069413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5189
  · exact FacP1.primeP11093
  · exact FacP14.primeP56910710159
  · exact FacP18.primeP531757781069413

private theorem hprime_8333 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (161983147, 1), (10216543327, 1), (1052498383314061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP161983147
  · exact FacP13.primeP10216543327
  · exact FacP18.primeP1052498383314061

private theorem hprime_8334 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (16433, 1), (917783, 1), (4078717, 1), (24966417903743843, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP16433
  · exact FacP5.primeP917783
  · exact FacP7.primeP4078717
  · exact FacP20.primeP24966417903743843

private theorem hprime_8335 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (91650099443827270129000240836931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP91650099443827270129000240836931

private theorem hprime_8336 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (81983441, 1), (1914857591, 1), (19914053212477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP9.primeP81983441
  · exact FacP12.primeP1914857591
  · exact FacP17.primeP19914053212477

private theorem hprime_8337 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (3413, 1), (19328538559529796158298941341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP3413
  · exact FacP27.primeP19328538559529796158298941341

private theorem hprime_8338 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (89, 1), (227, 1), (839, 1), (328331, 1), (602267, 1), (1079977, 1), (11729093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP227
  · exact FacP0.primeP839
  · exact FacP4.primeP328331
  · exact FacP5.primeP602267
  · exact FacP6.primeP1079977
  · exact FacP8.primeP11729093

private theorem hprime_8339 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (1710305436975991, 1), (21900793284307139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP19.primeP1710305436975991
  · exact FacP20.primeP21900793284307139

private theorem hprime_8340 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (173, 1), (69427, 1), (429520347973, 1), (47741140063361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP173
  · exact FacP3.primeP69427
  · exact FacP15.primeP429520347973
  · exact FacP17.primeP47741140063361

private theorem hprime_8341 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1740589132284376529399916694400359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1740589132284376529399916694400359

private theorem hprime_8342 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (11969, 1), (413159, 1), (5253033046625980373027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP1.primeP11969
  · exact FacP5.primeP413159
  · exact FacP24.primeP5253033046625980373027

private theorem hprime_8343 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (41632331803, 1), (2458969693622137910659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP13.primeP41632331803
  · exact FacP23.primeP2458969693622137910659

private theorem hprime_8344 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (197, 1), (4033753, 1), (144779301409, 1), (1163561525237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP7.primeP4033753
  · exact FacP14.primeP144779301409
  · exact FacP15.primeP1163561525237

private theorem hprime_8345 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1535704765356826249460646062066339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1535704765356826249460646062066339

private theorem hprime_8346 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (439, 1), (3963654688041033440402568643831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP439
  · exact FacP29.primeP3963654688041033440402568643831

private theorem hprime_8347 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1739935473433157797264277193964339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1739935473433157797264277193964339

private theorem hprime_8348 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (370949, 1), (28086227109903318376218083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP4.primeP370949
  · exact FacP26.primeP28086227109903318376218083

private theorem hprime_8349 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (109, 1), (337, 1), (1871, 1), (36534117163, 1), (22350086039971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP337
  · exact FacP0.primeP1871
  · exact FacP13.primeP36534117163
  · exact FacP17.primeP22350086039971

private theorem hprime_8350 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (499, 1), (1933, 1), (11489, 1), (8942808671, 1), (17548708397183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP499
  · exact FacP0.primeP1933
  · exact FacP1.primeP11489
  · exact FacP13.primeP8942808671
  · exact FacP17.primeP17548708397183

private theorem hprime_8351 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (419, 1), (36583, 1), (1006309, 1), (367234485017712139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP0.primeP419
  · exact FacP2.primeP36583
  · exact FacP5.primeP1006309
  · exact FacP21.primeP367234485017712139

private theorem hprime_8352 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (1361, 1), (395407, 1), (9586816636144674687461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP0.primeP1361
  · exact FacP5.primeP395407
  · exact FacP24.primeP9586816636144674687461

private theorem hprime_8353 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2879, 1), (36151, 1), (16701448858487135107377391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2879
  · exact FacP2.primeP36151
  · exact FacP26.primeP16701448858487135107377391

private theorem hprime_8354 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (175519, 1), (9901920780318387446093297161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP175519
  · exact FacP27.primeP9901920780318387446093297161

private theorem hprime_8355 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (101348373571, 1), (2449738295013604083737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP101348373571
  · exact FacP23.primeP2449738295013604083737

private theorem hprime_8356 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1737757497197208207628384369611739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1737757497197208207628384369611739

private theorem hprime_8357 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3297417917, 1), (526928503621420131737977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP3297417917
  · exact FacP25.primeP526928503621420131737977

private theorem hprime_8358 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (31, 1), (53, 1), (14233438031, 1), (43270772110463721059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP13.primeP14233438031
  · exact FacP22.primeP43270772110463721059

private theorem hprime_8359 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (3926707, 1), (4135101759790194124797511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP7.primeP3926707
  · exact FacP25.primeP4135101759790194124797511

private theorem hprime_8360 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (832771, 1), (9482929, 1), (31425190721327162303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP832771
  · exact FacP8.primeP9482929
  · exact FacP22.primeP31425190721327162303

private theorem hprime_8361 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (891935987429, 1), (1947444157699063598741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP891935987429
  · exact FacP23.primeP1947444157699063598741

private theorem hprime_8362 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (277, 1), (10303, 1), (46816916674122292175538353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP1.primeP10303
  · exact FacP26.primeP46816916674122292175538353

private theorem hprime_8363 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (25922057505921742768513182822127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP29.primeP25922057505921742768513182822127

private theorem hprime_8364 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (16267, 1), (1390979, 1), (378088074529563318541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP16267
  · exact FacP6.primeP1390979
  · exact FacP23.primeP378088074529563318541

private theorem hprime_8365 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (14797, 1), (1439903, 1), (332088822638362240747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP14797
  · exact FacP6.primeP1439903
  · exact FacP23.primeP332088822638362240747

private theorem hprime_8366 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11083, 1), (156667196976453494206302542623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP11083
  · exact FacP28.primeP156667196976453494206302542623

private theorem hprime_8367 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (390036539, 1), (4451464290665770956409781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP390036539
  · exact FacP26.primeP4451464290665770956409781

private theorem hprime_8368 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2908282942289, 1), (19256733430308022871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP16.primeP2908282942289
  · exact FacP22.primeP19256733430308022871

private theorem hprime_8369 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1264259119, 1), (398311703123, 1), (3447567145147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1264259119
  · exact FacP15.primeP398311703123
  · exact FacP16.primeP3447567145147

private theorem hprime_8370 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (123217, 1), (612556577783396017399795399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP3.primeP123217
  · exact FacP27.primeP612556577783396017399795399

private theorem hprime_8371 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (26251, 1), (9446754626182406020092757777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP26251
  · exact FacP27.primeP9446754626182406020092757777

private theorem hprime_8372 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (661, 1), (2322917, 1), (1130530546287648856974907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP661
  · exact FacP6.primeP2322917
  · exact FacP25.primeP1130530546287648856974907

private theorem hprime_8373 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (4973530708363858758178986759161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP29.primeP4973530708363858758178986759161

private theorem hprime_8374 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (38639, 1), (8043487, 1), (5583325401549482781113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP38639
  · exact FacP7.primeP8043487
  · exact FacP24.primeP5583325401549482781113

private theorem hprime_8375 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (842407, 1), (57090931, 1), (321013757, 1), (99439727111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP842407
  · exact FacP9.primeP57090931
  · exact FacP10.primeP321013757
  · exact FacP14.primeP99439727111

private theorem hprime_8376 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (207287, 1), (35836453, 1), (13732350094334539807, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP4.primeP207287
  · exact FacP9.primeP35836453
  · exact FacP22.primeP13732350094334539807

private theorem hprime_8377 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (841019, 1), (28939422623, 1), (253532950493237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP5.primeP841019
  · exact FacP13.primeP28939422623
  · exact FacP18.primeP253532950493237

private theorem hprime_8378 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3573316973, 1), (193696524611, 1), (2505151240913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP3573316973
  · exact FacP14.primeP193696524611
  · exact FacP16.primeP2505151240913

private theorem hprime_8379 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (133322168225304316510332967037803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP133322168225304316510332967037803

private theorem hprime_8380 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (1283, 1), (20162072877482014563292502269, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP1283
  · exact FacP27.primeP20162072877482014563292502269

private theorem hprime_8381 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2029, 1), (55219, 1), (503266219, 1), (4390334224227583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2029
  · exact FacP2.primeP55219
  · exact FacP11.primeP503266219
  · exact FacP19.primeP4390334224227583

private theorem hprime_8382 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (281, 1), (5212250758553, 1), (1140557991785579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP281
  · exact FacP16.primeP5212250758553
  · exact FacP19.primeP1140557991785579

private theorem hprime_8383 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (4134325281390672244741658149831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP419
  · exact FacP29.primeP4134325281390672244741658149831

private theorem hprime_8384 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (118649820611507, 1), (14598125008923373987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP118649820611507
  · exact FacP22.primeP14598125008923373987

private theorem hprime_8385 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (521, 1), (701, 1), (80714221963, 1), (58753143254715293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP521
  · exact FacP0.primeP701
  · exact FacP14.primeP80714221963
  · exact FacP20.primeP58753143254715293

private theorem hprime_8386 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (407698169, 1), (4247955733525155185517311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP407698169
  · exact FacP25.primeP4247955733525155185517311

private theorem hprime_8387 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (99473963, 1), (17403504197927829050018203, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP99473963
  · exact FacP26.primeP17403504197927829050018203

private theorem hprime_8388 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1730905787513509494348616038401209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1730905787513509494348616038401209

private theorem hprime_8389 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1990295762608253, 1), (28050434595721823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP19.primeP1990295762608253
  · exact FacP20.primeP28050434595721823

private theorem hprime_8390 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (41, 1), (53, 1), (133033, 1), (229459, 1), (3679219, 1), (996762721459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP3.primeP133033
  · exact FacP4.primeP229459
  · exact FacP7.primeP3679219
  · exact FacP15.primeP996762721459

private theorem hprime_8391 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (887, 1), (2531, 1), (3792821, 1), (24457949, 1), (46943813699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP887
  · exact FacP0.primeP2531
  · exact FacP7.primeP3792821
  · exact FacP8.primeP24457949
  · exact FacP14.primeP46943813699

private theorem hprime_8392 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (35305610434571, 1), (368495900409551023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP17.primeP35305610434571
  · exact FacP21.primeP368495900409551023

private theorem hprime_8393 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (15980065883039, 1), (327117132077566001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP17.primeP15980065883039
  · exact FacP21.primeP327117132077566001

private theorem hprime_8394 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2659, 1), (95873, 1), (181837, 1), (1077641, 1), (34631811400961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2659
  · exact FacP3.primeP95873
  · exact FacP4.primeP181837
  · exact FacP6.primeP1077641
  · exact FacP17.primeP34631811400961

private theorem hprime_8395 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (336685777, 1), (5138108571441709122467707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP336685777
  · exact FacP26.primeP5138108571441709122467707

private theorem hprime_8396 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (7970350376311286978899392828767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP7970350376311286978899392828767

private theorem hprime_8397 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1847, 1), (4651, 1), (609907, 1), (4083631, 1), (2607393958931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1847
  · exact FacP0.primeP4651
  · exact FacP5.primeP609907
  · exact FacP7.primeP4083631
  · exact FacP16.primeP2607393958931

private theorem hprime_8398 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (4670387, 1), (229122148153, 1), (230829807778007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP4670387
  · exact FacP14.primeP229122148153
  · exact FacP18.primeP230829807778007

private theorem hprime_8399 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (3659, 1), (1010694989, 1), (66782959977384737837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3659
  · exact FacP11.primeP1010694989
  · exact FacP22.primeP66782959977384737837

def facTablePart_20 : List BandCFacEntry := [
  { C := 3380195, D := 1824768, P := 1803544347443, Q := 1670440262400, lo := 21169793, hi := 42339583, k := 287973155015, N0 := 37165260556006862048127315953574108985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (191, 1), (1307, 1), (74381146532182973180206109, 1)], hprime := hprime_8000, heq := rfl },
  { C := 3380195, D := 1824768, P := 1953194007307, Q := 1809046337280, lo := 2118771, hi := 4237540, k := 3116042417215, N0 := 43588756661710174303185274389801601985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (3581, 1), (38655031963, 1), (687263463312994327, 1)], hprime := hprime_8001, heq := rfl },
  { C := 3380195, D := 1824768, P := 1953134019469, Q := 1808990776320, lo := 2119477, hi := 4238952, k := 3114908771065, N0 := 43586079240212998042711178491714870535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1279, 1), (6311, 1), (223919447130336620253537061, 1)], hprime := hprime_8002, heq := rfl },
  { C := 3380195, D := 1824768, P := 1953034039739, Q := 1808898174720, lo := 2120655, hi := 4241307, k := 3113019360815, N0 := 43581617053789446794320736038072760785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (3001, 1), (3606065471287832717559814277, 1)], hprime := hprime_8003, heq := rfl },
  { C := 3380195, D := 1824768, P := 1953014043793, Q := 1808879654400, lo := 2120891, hi := 4241779, k := 3112641478765, N0 := 43580724643915497922502605153819705235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (3974085883, 1), (64963870608307766229269, 1)], hprime := hprime_8004, heq := rfl },
  { C := 3380195, D := 1824768, P := 1952894068117, Q := 1808768532480, lo := 2122307, hi := 4244610, k := 3110374186465, N0 := 43575370376547134336613523093628936735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (58131467, 1), (1030100705357, 1), (2321237088887, 1)], hprime := hprime_8005, heq := rfl },
  { C := 3380195, D := 1824768, P := 1952794088387, Q := 1808675930880, lo := 2123488, hi := 4246973, k := 3108484776215, N0 := 43570908738338810645422232769494154985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (131849, 1), (20443081, 1), (23114694830301436639, 1)], hprime := hprime_8006, heq := rfl },
  { C := 3380195, D := 1824768, P := 1952714104603, Q := 1808601849600, lo := 2124434, hi := 4248865, k := 3106973248015, N0 := 43567339592236719959628946149038527985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67141, 1), (1916939, 1), (14037109123180820182861, 1)], hprime := hprime_8007, heq := rfl },
  { C := 3380195, D := 1824768, P := 1952414165413, Q := 1808324044800, lo := 2127990, hi := 4255976, k := 3101305017265, N0 := 43553956596365045336252107629909830735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1806093991140992964389471599830389, 1)], hprime := hprime_8008, heq := rfl },
  { C := 3380195, D := 1824768, P := 1952374173521, Q := 1808287004160, lo := 2128465, hi := 4256927, k := 3100549253165, N0 := 43552172352243136527674955597386414035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (61, 1), (89, 1), (1223, 1), (1493, 1), (14014354442604311205803, 1)], hprime := hprime_8009, heq := rfl },
  { C := 3380195, D := 1824768, P := 1952314185683, Q := 1808231443200, lo := 2129178, hi := 4258353, k := 3099415607015, N0 := 43549496054587176759459121564789704985, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (151, 1), (1979, 1), (52951659239, 1), (708871762388729, 1)], hprime := hprime_8010, heq := rfl },
  { C := 3380195, D := 1824768, P := 60879551059, Q := 56386579200, lo := 2129939, hi := 4259876, k := 96615374695, N0 := 42347384898625207073133721797681305, pe := [(5, 1), (7, 1), (17, 2), (23, 1), (208524210997, 1), (872923904467836497, 1)], hprime := hprime_8011, heq := rfl },
  { C := 3380195, D := 1824768, P := 1952194210007, Q := 1808120321280, lo := 2130606, hi := 4261208, k := 3097148314715, N0 := 43544143705972109623767071957874584485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (2437, 1), (65714969, 1), (36254528614519766533, 1)], hprime := hprime_8012, heq := rfl },
  { C := 3380195, D := 1824768, P := 1952134222169, Q := 1808064760320, lo := 2131320, hi := 4262638, k := 3096014668565, N0 := 43541467655013002256290856383556173035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2131, 1), (807077, 1), (15513643021, 1), (2182940453357, 1)], hprime := hprime_8013, heq := rfl },
  { C := 3380195, D := 1824768, P := 1952014246493, Q := 1807953638400, lo := 2132751, hi := 4265499, k := 3093747376265, N0 := 43536115799791639922078043693197647735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6989009, 1), (25470919, 1), (415114229, 1), (24430625071, 1)], hprime := hprime_8014, heq := rfl },
  { C := 3380195, D := 1824768, P := 1803424371767, Q := 1670329140480, lo := 21336372, hi := 42672740, k := 285705862715, N0 := 37160316079521097468604450700111020485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (383, 1), (1055851, 1), (60483497, 1), (4846302048055903, 1)], hprime := hprime_8015, heq := rfl },
  { C := 3380195, D := 1824768, P := 1951894270817, Q := 1807842516480, lo := 2134184, hi := 4268365, k := 3091480083965, N0 := 43530764273499414122184722280543519235, pe := [(5, 1), (7, 4), (13, 1), (17, 1), (53, 1), (3089, 1), (100218541064024546308206871, 1)], hprime := hprime_8016, heq := rfl },
  { C := 3380195, D := 1824768, P := 1951634323519, Q := 1807601752320, lo := 2137296, hi := 4274589, k := 3086567617315, N0 := 43519170428275934944317447353028824285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2999, 1), (3863, 1), (5371482560996884899051883, 1)], hprime := hprime_8017, heq := rfl },
  { C := 3380195, D := 1824768, P := 1951574335681, Q := 1807546191360, lo := 2138016, hi := 4276029, k := 3085433971165, N0 := 43516495144818146156920044760020672035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61178479, 1), (3861734099, 1), (7638104589513829, 1)], hprime := hprime_8018, heq := rfl },
  { C := 3380195, D := 1824768, P := 1951534343789, Q := 1807509150720, lo := 2138496, hi := 4276989, k := 3084678207065, N0 := 43514711668197555928421705708807514535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (670297, 1), (13665179542422683000392001, 1)], hprime := hprime_8019, heq := rfl },
  { C := 3380195, D := 1824768, P := 1951234404599, Q := 1807231345920, lo := 2142103, hi := 4284204, k := 3079009976315, N0 := 43501336758500487773732361099911905285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1803911953493696362170116570595559, 1)], hprime := hprime_8020, heq := rfl },
  { C := 3380195, D := 1824768, P := 1951214408653, Q := 1807212825600, lo := 2142344, hi := 4284686, k := 3078632094265, N0 := 43500445170949380237712958409919841735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (41, 1), (53, 1), (175729643, 1), (1106245771, 1), (13313032948429, 1)], hprime := hprime_8021, heq := rfl },
  { C := 3380195, D := 1824768, P := 1951174416761, Q := 1807175784960, lo := 2142826, hi := 4285650, k := 3077876330165, N0 := 43498662023257926543534110636411081035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (56813, 1), (324847, 1), (110962088947, 1), (880820523377, 1)], hprime := hprime_8022, heq := rfl },
  { C := 3380195, D := 1824768, P := 1803344387983, Q := 1670255059200, lo := 21448901, hi := 42897799, k := 284194334515, N0 := 37157019944602330267988924574304737485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (397, 1), (1879, 1), (3673, 1), (480573077, 1), (68834638493729, 1)], hprime := hprime_8023, heq := rfl },
  { C := 3380195, D := 1824768, P := 1950974457301, Q := 1806990581760, lo := 2145241, hi := 4290478, k := 3074097509665, N0 := 43489746833015885629839023898374605535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (64965127231, 1), (27759990932446629350939, 1)], hprime := hprime_8024, heq := rfl },
  { C := 3380195, D := 1824768, P := 1950914469463, Q := 1806935020800, lo := 2145966, hi := 4291929, k := 3072963863515, N0 := 43487072454113222311820222319053544485, pe := [(5, 1), (7, 3), (13, 1), (19, 1), (53, 1), (132398695110343, 1), (14629838095155083, 1)], hprime := hprime_8025, heq := rfl },
  { C := 3380195, D := 1824768, P := 1950874477571, Q := 1806897980160, lo := 2146450, hi := 4292897, k := 3072208099415, N0 := 43485289580529382396240950610298447785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (106073324097838500314036786013827, 1)], hprime := hprime_8026, heq := rfl },
  { C := 3380195, D := 1824768, P := 1950814489733, Q := 1806842419200, lo := 2147176, hi := 4294349, k := 3071074453265, N0 := 43482615338680525967521937063354218735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (797, 1), (2957, 1), (670279, 1), (30527543, 1), (2876258588081, 1)], hprime := hprime_8027, heq := rfl },
  { C := 3380195, D := 1824768, P := 1950634526219, Q := 1806675736320, lo := 2149358, hi := 4298714, k := 3067673514815, N0 := 43474593106527661482844133339078126785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (7459192001, 1), (34526967310005511280237, 1)], hprime := hprime_8028, heq := rfl },
  { C := 3380195, D := 1824768, P := 1950494554597, Q := 1806546094080, lo := 2151059, hi := 4302115, k := 3065028340465, N0 := 43468354104298534825925050207736894735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (359, 1), (557, 1), (1287769830212005732002781529, 1)], hprime := hprime_8029, heq := rfl },
  { C := 3380195, D := 1824768, P := 1950374578921, Q := 1806434972160, lo := 2152519, hi := 4305035, k := 3062761048165, N0 := 43463006744442038460745284979338459035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (920333, 1), (1958337347214632221316860573, 1)], hprime := hprime_8030, heq := rfl },
  { C := 3380195, D := 1824768, P := 1950314591083, Q := 1806379411200, lo := 2153250, hi := 4306496, k := 3061627402015, N0 := 43460333187862216478525211594278389985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (8741, 1), (855514987945273863156582319, 1)], hprime := hprime_8031, heq := rfl },
  { C := 3380195, D := 1824768, P := 1950134627569, Q := 1806212728320, lo := 2155445, hi := 4310888, k := 3058226463565, N0 := 43452313011516455333344228355654778035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (797399, 1), (2259695633454209078197701991, 1)], hprime := hprime_8032, heq := rfl },
  { C := 3380195, D := 1824768, P := 1950094635677, Q := 1806175687680, lo := 2155934, hi := 4311865, k := 3057470699465, N0 := 43450530850612411242123854415259207735, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (67, 1), (201007, 1), (3111382325763788499396067, 1)], hprime := hprime_8033, heq := rfl },
  { C := 3380195, D := 1824768, P := 1950074639731, Q := 1806157167360, lo := 2156178, hi := 4312354, k := 3057092817415, N0 := 43449639783865769885443646248299105785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (46883144578279, 1), (5490149121409386803, 1)], hprime := hprime_8034, heq := rfl },
  { C := 3380195, D := 1824768, P := 1950034647839, Q := 1806120126720, lo := 2156667, hi := 4313331, k := 3056337053315, N0 := 43447857677783248549943187520854268285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (83, 1), (113, 1), (100943, 1), (146387840794372476033719, 1)], hprime := hprime_8035, heq := rfl },
  { C := 3380195, D := 1824768, P := 1949894676217, Q := 1805990484480, lo := 2158380, hi := 4316758, k := 3053691878965, N0 := 43441620594307418343221136842788684235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (22091, 1), (836982901, 1), (3359609438769355451, 1)], hprime := hprime_8036, heq := rfl },
  { C := 3380195, D := 1824768, P := 1949834688379, Q := 1805934923520, lo := 2159116, hi := 4318228, k := 3052558232815, N0 := 43438947695585869429640046013137408785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (31669915967, 1), (56878105007641681661077, 1)], hprime := hprime_8037, heq := rfl },
  { C := 3380195, D := 1824768, P := 1803244408253, Q := 1670162457600, lo := 21591257, hi := 43182511, k := 282304924265, N0 := 37152899981534581601169198965612131735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1439, 1), (344613878797, 1), (443827138374203369, 1)], hprime := hprime_8038, heq := rfl },
  { C := 3380195, D := 1824768, P := 1949494757297, Q := 1805620078080, lo := 2163292, hi := 4326580, k := 3046134237965, N0 := 43423802822773570331411462345384277235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1272211, 1), (1415407333283091979319524699, 1)], hprime := hprime_8039, heq := rfl },
  { C := 3380195, D := 1824768, P := 1949414773513, Q := 1805545996800, lo := 2164277, hi := 4328551, k := 3044622709765, N0 := 43420239707038982774808849149509258235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (1807061, 1), (14871587636328237721777447, 1)], hprime := hprime_8040, heq := rfl },
  { C := 3380195, D := 1824768, P := 1949374781621, Q := 1805508956160, lo := 2164770, hi := 4329537, k := 3043866945665, N0 := 43418458203993211752227457764522481535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (42443, 1), (277069147, 1), (21872319942984355547, 1)], hprime := hprime_8041, heq := rfl },
  { C := 3380195, D := 1824768, P := 1949234809999, Q := 1805379313920, lo := 2166497, hi := 4332991, k := 3041221771315, N0 := 43412223231146007640722142785060110285, pe := [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (1153, 1), (5187151809007711479721443803, 1)], hprime := hprime_8042, heq := rfl },
  { C := 3380195, D := 1824768, P := 1948934870809, Q := 1805101509120, lo := 2170209, hi := 4340414, k := 3035553540565, N0 := 43398864082636731755508421899500181035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (383, 1), (514868873, 1), (294397414516348141121, 1)], hprime := hprime_8043, heq := rfl },
  { C := 3380195, D := 1824768, P := 1948774903241, Q := 1804953346560, lo := 2172194, hi := 4344384, k := 3032530484165, N0 := 43391740044028466871099804025779455035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (31069, 1), (71287, 1), (229897, 1), (3533856272794518499, 1)], hprime := hprime_8044, heq := rfl },
  { C := 3380195, D := 1824768, P := 1948714915403, Q := 1804897785600, lo := 2172939, hi := 4345875, k := 3031396838015, N0 := 43389068680309555117676339158748697985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (29496006961390302014375338904599, 1)], hprime := hprime_8045, heq := rfl },
  { C := 3380195, D := 1824768, P := 1948594939727, Q := 1804786663680, lo := 2174432, hi := 4348860, k := 3029129545715, N0 := 43383726199568584011569027882965481485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (23563, 1), (62477, 1), (193841, 1), (88456481, 1), (71271111809, 1)], hprime := hprime_8046, heq := rfl },
  { C := 3380195, D := 1824768, P := 1948514955943, Q := 1804712582400, lo := 2175428, hi := 4350853, k := 3027618017515, N0 := 43380164728479679126563871075612446485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4278049, 1), (5276423, 1), (79692705538895791057, 1)], hprime := hprime_8047, heq := rfl },
  { C := 3380195, D := 1824768, P := 1948295000537, Q := 1804508858880, lo := 2178173, hi := 4356343, k := 3023461314965, N0 := 43370371436781128583948524033464176235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (18691, 1), (1427116999279, 1), (67423882724114701, 1)], hprime := hprime_8048, heq := rfl },
  { C := 3380195, D := 1824768, P := 1948275004591, Q := 1804490338560, lo := 2178423, hi := 4356843, k := 3023083432915, N0 := 43369481192357328563067044060765066285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (150517, 1), (15691055745041, 1), (761481298288147, 1)], hprime := hprime_8049, heq := rfl },
  { C := 3380195, D := 1824768, P := 1948235012699, Q := 1804453297920, lo := 2178923, hi := 4357843, k := 3022327668815, N0 := 43367700730920489899164041721842212785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (53959, 1), (21723641, 1), (1534202271702928097861, 1)], hprime := hprime_8050, heq := rfl },
  { C := 3380195, D := 1824768, P := 1948215016753, Q := 1804434777600, lo := 2179173, hi := 4358343, k := 3021949786765, N0 := 43366810513907451256142519355618469235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (149, 1), (467, 1), (1539961, 1), (1290963586462227657731, 1)], hprime := hprime_8051, heq := rfl },
  { C := 3380195, D := 1824768, P := 1803104436631, Q := 1670032815360, lo := 21793787, hi := 43587571, k := 279659749915, N0 := 37147132416990392757660989604097613285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1493, 1), (3463, 1), (42562554794550303049143643, 1)], hprime := hprime_8052, heq := rfl },
  { C := 3380195, D := 1824768, P := 1947995061347, Q := 1804231054080, lo := 2181928, hi := 4363853, k := 3017793084215, N0 := 43357018729800776495824840669615350985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (243628787, 1), (121627067801, 1), (60675491922697, 1)], hprime := hprime_8053, heq := rfl },
  { C := 3380195, D := 1824768, P := 1947875085671, Q := 1804119932160, lo := 2183434, hi := 4366865, k := 3015525791915, N0 := 43351678222634624595634477060058515285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (22105871, 1), (4241872121, 1), (1009020161642971, 1)], hprime := hprime_8054, heq := rfl },
  { C := 3380195, D := 1824768, P := 1947795101887, Q := 1804045850880, lo := 2184439, hi := 4368876, k := 3014014263715, N0 := 43348118067262265847907285363523067485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (349, 1), (65671069, 1), (2285052761, 1), (1107198637009, 1)], hprime := hprime_8055, heq := rfl },
  { C := 3380195, D := 1824768, P := 1947735114049, Q := 1803990289920, lo := 2185194, hi := 4370385, k := 3012880617565, N0 := 43345448046670661609621743213785264035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (10993, 1), (318436177, 1), (1293382838512883477, 1)], hprime := hprime_8056, heq := rfl },
  { C := 3380195, D := 1824768, P := 1947695122157, Q := 1803953249280, lo := 2185698, hi := 4371392, k := 3012124853465, N0 := 43343668078627527747197977791419005735, pe := [(5, 1), (7, 2), (13, 2), (31, 1), (53, 1), (637140643047872389018588450009, 1)], hprime := hprime_8057, heq := rfl },
  { C := 3380195, D := 1824768, P := 1947315199183, Q := 1803601363200, lo := 2190492, hi := 4380982, k := 3004945094515, N0 := 43326760205033387681859387109551417485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (7015949, 1), (8830484406072885598199159, 1)], hprime := hprime_8058, heq := rfl },
  { C := 3380195, D := 1824768, P := 1947275207291, Q := 1803564322560, lo := 2190999, hi := 4381994, k := 3004189330415, N0 := 43324980620740913109475028177840288785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (439, 1), (584640033573006568677962355883, 1)], hprime := hprime_8059, heq := rfl },
  { C := 3380195, D := 1824768, P := 1947095243777, Q := 1803397639680, lo := 2193279, hi := 4386555, k := 3000788391965, N0 := 43316972943702340268434713491983755235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (444123203, 1), (3114074683, 1), (1298788236796961, 1)], hprime := hprime_8060, heq := rfl },
  { C := 3380195, D := 1824768, P := 1803004456901, Q := 1669940213760, lo := 21940813, hi := 43881623, k := 277770339665, N0 := 37143013002137871648040416124912335535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (157, 1), (4481, 1), (9234212397149, 1), (13946540322269, 1)], hprime := hprime_8061, heq := rfl },
  { C := 3380195, D := 1824768, P := 1946895284317, Q := 1803212436480, lo := 2195819, hi := 4391635, k := 2997009571465, N0 := 43308076392778036299510799157196431735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (3977209, 1), (15152311, 1), (488533673260243151, 1)], hprime := hprime_8062, heq := rfl },
  { C := 3380195, D := 1824768, P := 1946835296479, Q := 1803156875520, lo := 2196582, hi := 4393161, k := 2995875925315, N0 := 43305407605670694064923349298850116285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (751, 1), (43541606239, 1), (54917464935909311231, 1)], hprime := hprime_8063, heq := rfl },
  { C := 3380195, D := 1824768, P := 1946775308641, Q := 1803101314560, lo := 2197346, hi := 4394689, k := 2994742279165, N0 := 43302738900795635963915772259929900035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1285111, 1), (144840803, 1), (9647094555249832573, 1)], hprime := hprime_8064, heq := rfl },
  { C := 3380195, D := 1824768, P := 1946735316749, Q := 1803064273920, lo := 2197855, hi := 4395708, k := 2993986515065, N0 := 43300959809896866193010650244775366535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (67, 1), (131, 1), (281, 1), (101627, 1), (13001609984186413441, 1)], hprime := hprime_8065, heq := rfl },
  { C := 3380195, D := 1824768, P := 1946675328911, Q := 1803008712960, lo := 2198620, hi := 4397237, k := 2992852868915, N0 := 43298291242075614981302861238231982285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (2207836008979, 1), (1811216382975073829, 1)], hprime := hprime_8066, heq := rfl },
  { C := 3380195, D := 1824768, P := 1946475369451, Q := 1802823509760, lo := 2201174, hi := 4402344, k := 2989074048415, N0 := 43289396609904607462575979356720306785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1795123226618478435105783925221659, 1)], hprime := hprime_8067, heq := rfl },
  { C := 3380195, D := 1824768, P := 1946435377559, Q := 1802786469120, lo := 2201685, hi := 4403367, k := 2988318284315, N0 := 43287617793113451470270433406319437285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (256435637529181312581205730910337, 1)], hprime := hprime_8068, heq := rfl },
  { C := 3380195, D := 1824768, P := 1946415381613, Q := 1802767948800, lo := 2201941, hi := 4403879, k := 2987940402265, N0 := 43286728398423254163047639234356685735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (5938327, 1), (10423303661553735211282183, 1)], hprime := hprime_8069, heq := rfl },
  { C := 3380195, D := 1824768, P := 1802944469063, Q := 1669884652800, lo := 22029993, hi := 44059982, k := 276636693515, N0 := 37140541462869404493707902463302634485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (4027, 1), (3215732434841, 1), (382418628790507, 1)], hprime := hprime_8070, heq := rfl },
  { C := 3380195, D := 1824768, P := 1946315401883, Q := 1802675347200, lo := 2203221, hi := 4406439, k := 2986050992015, N0 := 43282281562026074516233456406919759985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (303431, 1), (1629983, 1), (3628940573196950083843, 1)], hprime := hprime_8071, heq := rfl },
  { C := 3380195, D := 1824768, P := 1946195426207, Q := 1802564225280, lo := 2204759, hi := 4409515, k := 2983783699715, N0 := 43276945659867834096515970685224479485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (1217, 1), (283541, 1), (17306061301, 1), (597443262929, 1)], hprime := hprime_8072, heq := rfl },
  { C := 3380195, D := 1824768, P := 1946135438369, Q := 1802508664320, lo := 2205529, hi := 4411055, k := 2982650053565, N0 := 43274277832137140087027037053515988035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (51157, 1), (4546049413, 1), (593553664097888173, 1)], hprime := hprime_8073, heq := rfl },
  { C := 3380195, D := 1824768, P := 1946075450531, Q := 1802453103360, lo := 2206300, hi := 4412597, k := 2981516407415, N0 := 43271610086638730211117976241233595785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (326951, 1), (372971, 1), (203165437, 1), (1081019242201, 1)], hprime := hprime_8074, heq := rfl },
  { C := 3380195, D := 1824768, P := 1945695527557, Q := 1802101217280, lo := 2211194, hi := 4422385, k := 2974336648465, N0 := 43254716274765176987937637681228970735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1793685103660177357990364407266389, 1)], hprime := hprime_8075, heq := rfl },
  { C := 3380195, D := 1824768, P := 1945515564043, Q := 1801934534400, lo := 2213520, hi := 4427038, k := 2970935710015, N0 := 43246715094077050699707275730034273985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (3697, 1), (694044349, 1), (6185157205649028151, 1)], hprime := hprime_8076, heq := rfl },
  { C := 3380195, D := 1824768, P := 1945415584313, Q := 1801841932800, lo := 2214815, hi := 4429627, k := 2969046299765, N0 := 43242270313486974392389913388249828235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (214243, 1), (464171, 1), (783986781735689546431, 1)], hprime := hprime_8077, heq := rfl },
  { C := 3380195, D := 1824768, P := 1945295608637, Q := 1801730810880, lo := 2216371, hi := 4432739, k := 2966779007465, N0 := 43236936878297257980068612249337523735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1792947828252011527268032852968589, 1)], hprime := hprime_8078, heq := rfl },
  { C := 3380195, D := 1824768, P := 1945035661339, Q := 1801490046720, lo := 2219750, hi := 4439498, k := 2961866540815, N0 := 43225382230462549141940714581596780785, pe := [(5, 1), (7, 4), (13, 1), (53, 1), (433501, 1), (12055003820971698780708113, 1)], hprime := hprime_8079, heq := rfl },
  { C := 3380195, D := 1824768, P := 1944875693771, Q := 1801341884160, lo := 2221836, hi := 4443668, k := 2958843484415, N0 := 43218272445450200744710052075066582785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (67157, 1), (249404951653305378076693741, 1)], hprime := hprime_8080, heq := rfl },
  { C := 3380195, D := 1824768, P := 1944815705933, Q := 1801286323200, lo := 2222619, hi := 4445234, k := 2957709838265, N0 := 43215606426829757673978320470732273735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3313, 1), (540918592760601322731465011053, 1)], hprime := hprime_8081, heq := rfl },
  { C := 3380195, D := 1824768, P := 1802804497441, Q := 1669755010560, lo := 22240948, hi := 44481893, k := 273991519165, N0 := 37134774857701863875298209328425940035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3907, 1), (394139641944777170980407572987, 1)], hprime := hprime_8082, heq := rfl },
  { C := 3380195, D := 1824768, P := 1944675734311, Q := 1801156680960, lo := 2224448, hi := 4448893, k := 2955064663915, N0 := 43209386036507606583970452136164827285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (3606917, 1), (17129973162594878472497063, 1)], hprime := hprime_8083, heq := rfl },
  { C := 3380195, D := 1824768, P := 1944435782959, Q := 1800934437120, lo := 2227592, hi := 4455181, k := 2950530079315, N0 := 43198723551849994216921066894398842285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (790493069, 1), (2266133973314182352872411, 1)], hprime := hprime_8084, heq := rfl },
  { C := 3380195, D := 1824768, P := 1944395791067, Q := 1800897396480, lo := 2228117, hi := 4456230, k := 2949774315215, N0 := 43196946598990611919092638184322887985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (18650661443217857, 1), (96044288732769227, 1)], hprime := hprime_8085, heq := rfl },
  { C := 3380195, D := 1824768, P := 1944315807283, Q := 1800823315200, lo := 2229167, hi := 4458332, k := 2948262787015, N0 := 43193392802914892834875611190072444985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (12553, 1), (6581963, 1), (1667568699777481225477, 1)], hprime := hprime_8086, heq := rfl },
  { C := 3380195, D := 1824768, P := 1944035864039, Q := 1800564030720, lo := 2232853, hi := 4465703, k := 2942972438315, N0 := 43180955667901853910234236182161283285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (448927, 1), (1211820857483, 1), (143107698788413, 1)], hprime := hprime_8087, heq := rfl },
  { C := 3380195, D := 1824768, P := 1802744509603, Q := 1669699449600, lo := 22332610, hi := 44665216, k := 272857873015, N0 := 37132303592541010499565271731569902985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (2614263332323576193132670507551, 1)], hprime := hprime_8088, heq := rfl },
  { C := 3380195, D := 1824768, P := 1943915888363, Q := 1800452908800, lo := 2234437, hi := 4468870, k := 2940705146015, N0 := 43175626015397207642587084736849541985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (619, 1), (7775450747573, 1), (53141904329307371, 1)], hprime := hprime_8089, heq := rfl },
  { C := 3380195, D := 1824768, P := 1943735924849, Q := 1800286225920, lo := 2236817, hi := 4473630, k := 2937304207565, N0 := 43167632153382369242965403714577674035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (5442787171, 1), (19346423354711123173787, 1)], hprime := hprime_8090, heq := rfl },
  { C := 3380195, D := 1824768, P := 1802704517711, Q := 1669662408960, lo := 22394142, hi := 44788281, k := 272102108915, N0 := 37130656128118377212176576011124822285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (36721, 1), (41930578844256108479973842479, 1)], hprime := hprime_8091, heq := rfl },
  { C := 3380195, D := 1824768, P := 1943375997821, Q := 1799952860160, lo := 2241593, hi := 4483183, k := 2930502330665, N0 := 43151646649624364050378607794538616535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (22114618911467, 1), (80915299653738745127, 1)], hprime := hprime_8092, heq := rfl },
  { C := 3380195, D := 1824768, P := 1943316009983, Q := 1799897299200, lo := 2242392, hi := 4484780, k := 2929368684515, N0 := 43148982686811024319143696675856787485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (89, 1), (359, 1), (811, 1), (3433, 1), (78554989, 1), (13476490475533, 1)], hprime := hprime_8093, heq := rfl },
  { C := 3380195, D := 1824768, P := 1943136046469, Q := 1799730616320, lo := 2244790, hi := 4489577, k := 2925967746065, N0 := 43140991291764709926918200236367895535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (599, 1), (356351, 1), (2580857, 1), (84488849, 1), (114052501, 1)], hprime := hprime_8094, heq := rfl },
  { C := 3380195, D := 1824768, P := 1942836107279, Q := 1799452811520, lo := 2248800, hi := 4497597, k := 2920299515315, N0 := 43127673944666535278139829225741726285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (57690868278566459475951695472289, 1)], hprime := hprime_8095, heq := rfl },
  { C := 3380195, D := 1824768, P := 1942696135657, Q := 1799323169280, lo := 2250677, hi := 4501350, k := 2917654340965, N0 := 43121459886230262473782167986983918235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3914015821801, 1), (456860501766909132689, 1)], hprime := hprime_8096, heq := rfl },
  { C := 3380195, D := 1824768, P := 1942296216737, Q := 1798952762880, lo := 2256057, hi := 4512111, k := 2910096699965, N0 := 43103707900523721325870749030458871235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2330123, 1), (13368378809, 1), (57381219608657227, 1)], hprime := hprime_8097, heq := rfl },
  { C := 3380195, D := 1824768, P := 1942276220791, Q := 1798934242560, lo := 2256327, hi := 4512651, k := 2909718817915, N0 := 43102820397176059090985029705296401285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (213768743, 1), (36020519033, 1), (232126248474761, 1)], hprime := hprime_8098, heq := rfl },
  { C := 3380195, D := 1824768, P := 1942236228899, Q := 1798897201920, lo := 2256867, hi := 4513730, k := 2908963053815, N0 := 43101045417891495999073548661446827785, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (38728307837, 1), (507143220086953299677, 1)], hprime := hprime_8099, heq := rfl },
  { C := 3380195, D := 1824768, P := 1941996277547, Q := 1798674958080, lo := 2260111, hi := 4520219, k := 2904428469215, N0 := 43090396309685436027683475379659645985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5399, 1), (1140749, 1), (16065095317, 1), (18059531983117, 1)], hprime := hprime_8100, heq := rfl },
  { C := 3380195, D := 1824768, P := 188566282297, Q := 174649896960, lo := 2262155, hi := 4524306, k := 281762902645, N0 := 406267217367578615397119671601679755, pe := [(5, 1), (7, 1), (19, 1), (139, 1), (5711, 1), (769596659252069969382564743, 1)], hprime := hprime_8101, heq := rfl },
  { C := 3380195, D := 1824768, P := 1941636350519, Q := 1798341592320, lo := 2264996, hi := 4529990, k := 2897626592315, N0 := 43074425114344870077994550039761849285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1984242745657, 1), (900196712252064277087, 1)], hprime := hprime_8102, heq := rfl },
  { C := 3380195, D := 1824768, P := 1941576362681, Q := 1798286031360, lo := 2265813, hi := 4531623, k := 2896492946165, N0 := 43071763536267770220575950684436897035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (509548993, 1), (3505253567876725848200713, 1)], hprime := hprime_8103, heq := rfl },
  { C := 3380195, D := 1824768, P := 1802524554197, Q := 1669495726080, lo := 22675319, hi := 45350636, k := 268701170465, N0 := 37123242990494090153616745775965504735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (505459, 1), (169454118377, 1), (137198474973733, 1)], hprime := hprime_8104, heq := rfl },
  { C := 3380195, D := 1824768, P := 1941396399167, Q := 1798119348480, lo := 2268266, hi := 4536529, k := 2893092007715, N0 := 43063779295430175449799389535018635485, pe := [(5, 1), (7, 2), (13, 1), (53, 2), (61, 2), (4231, 1), (6491801551, 1), (47095892822309, 1)], hprime := hprime_8105, heq := rfl },
  { C := 3380195, D := 1824768, P := 1941276423491, Q := 1798008226560, lo := 2269905, hi := 4539807, k := 2890824715415, N0 := 43058456879366532937181046199203623785, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (383, 1), (202695723206418241918676729851, 1)], hprime := hprime_8106, heq := rfl },
  { C := 3380195, D := 1824768, P := 1802504558251, Q := 1669477205760, lo := 22707001, hi := 45414000, k := 268323288415, N0 := 37122419354220438332432249538406746785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (15073, 1), (1462668077137, 1), (69823806987603659, 1)], hprime := hprime_8107, heq := rfl },
  { C := 3380195, D := 1824768, P := 1941096459977, Q := 1797841543680, lo := 2272368, hi := 4544733, k := 2887423776965, N0 := 43050473872013200170102577341176850235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (59167, 1), (306931392997, 1), (98303687746098811, 1)], hprime := hprime_8108, heq := rfl },
  { C := 3380195, D := 1824768, P := 1941016476193, Q := 1797767462400, lo := 2273464, hi := 4546926, k := 2885912248765, N0 := 43046926106304984215076223771507015235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1439, 1), (72970137269350092341066407103, 1)], hprime := hprime_8109, heq := rfl },
  { C := 3380195, D := 1824768, P := 1940796520787, Q := 1797563738880, lo := 2276486, hi := 4552968, k := 2881755546215, N0 := 43037170504403328229902585632987544985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (29256785623806234627044989774399, 1)], hprime := hprime_8110, heq := rfl },
  { C := 3380195, D := 1824768, P := 1940736532949, Q := 1797508177920, lo := 2277311, hi := 4554619, k := 2880621900065, N0 := 43034510077578206242602205749627981535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1784553600563060594758540566022309, 1)], hprime := hprime_8111, heq := rfl },
  { C := 3380195, D := 1824768, P := 1940616557273, Q := 1797397056000, lo := 2278964, hi := 4557925, k := 2878354607765, N0 := 43029189470624814668741064441187152235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (557, 1), (110464493642966498267586226513, 1)], hprime := hprime_8112, heq := rfl },
  { C := 3380195, D := 1824768, P := 1940536573489, Q := 1797322974720, lo := 2280067, hi := 4560132, k := 2876843079565, N0 := 43025642582060962805233354278729042035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (719, 1), (4199303, 1), (590927221206999412318937, 1)], hprime := hprime_8113, heq := rfl },
  { C := 3380195, D := 1824768, P := 1802444570413, Q := 1669421644800, lo := 22802585, hi := 45605167, k := 267189642265, N0 := 37119948500221005624598676038681205735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1539288762190379665129532491755389, 1)], hprime := hprime_8114, heq := rfl },
  { C := 3380195, D := 1824768, P := 1940476585651, Q := 1797267413760, lo := 2280896, hi := 4561789, k := 2875709433415, N0 := 43022982511575738730112423279549241785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (227, 1), (94947299, 1), (428891527223579915531, 1)], hprime := hprime_8115, heq := rfl },
  { C := 3380195, D := 1824768, P := 1940436593759, Q := 1797230373120, lo := 2281448, hi := 4562894, k := 2874953669315, N0 := 43021209176936858309798398624221652285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1784002039267545441003458371313359, 1)], hprime := hprime_8116, heq := rfl },
  { C := 3380195, D := 1824768, P := 1940316618083, Q := 1797119251200, lo := 2283108, hi := 4566213, k := 2872686377015, N0 := 43015889392306308071735985510041814985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6829, 1), (208317767558137, 1), (1253886466605943, 1)], hprime := hprime_8117, heq := rfl },
  { C := 3380195, D := 1824768, P := 1940296622137, Q := 1797100730880, lo := 2283385, hi := 4566766, k := 2872308494965, N0 := 43015002793513771306228867198566436235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (863, 1), (17497, 1), (118129482562565903101885999, 1)], hprime := hprime_8118, heq := rfl },
  { C := 3380195, D := 1824768, P := 1940176646461, Q := 1796989608960, lo := 2285047, hi := 4570091, k := 2870041202665, N0 := 43009683392633880358205860575041728535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (607043333251, 1), (48164765526445040219, 1)], hprime := hprime_8119, heq := rfl },
  { C := 3380195, D := 1824768, P := 1939876707271, Q := 1796711804160, lo := 2289215, hi := 4578427, k := 2864372971915, N0 := 42996386329499125325796118356186695285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (351423959, 1), (5073566103311888829626401, 1)], hprime := hprime_8120, heq := rfl },
  { C := 3380195, D := 1824768, P := 1939776727541, Q := 1796619202560, lo := 2290608, hi := 4581213, k := 2862483561665, N0 := 42991954431966896612658831057824457535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (43, 1), (53, 1), (1429662313149880978712462256347, 1)], hprime := hprime_8121, heq := rfl },
  { C := 3380195, D := 1824768, P := 1939636755919, Q := 1796489560320, lo := 2292561, hi := 4585120, k := 2859838387315, N0 := 42985750159172435704306035330772454285, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (83, 1), (170921, 1), (311787486075029380427471, 1)], hprime := hprime_8122, heq := rfl },
  { C := 3380195, D := 1824768, P := 1939536776189, Q := 1796396958720, lo := 2293959, hi := 4587914, k := 2857948977065, N0 := 42981318809855434548367900161917544535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (306689, 1), (5811580679065223456816450381, 1)], hprime := hprime_8123, heq := rfl },
  { C := 3380195, D := 1824768, P := 1939396804567, Q := 1796267316480, lo := 2295918, hi := 4591833, k := 2855303802715, N0 := 42975115304562292220093917416175800485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10344163339, 1), (172279822130840447941301, 1)], hprime := hprime_8124, heq := rfl },
  { C := 3380195, D := 1824768, P := 1939176849161, Q := 1796063592960, lo := 2299005, hi := 4598006, k := 2851147100165, N0 := 42965367843656765459327688400840151035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (367, 1), (4854731369912534846291999835127, 1)], hprime := hprime_8125, heq := rfl },
  { C := 3380195, D := 1824768, P := 1939116861323, Q := 1796008032000, lo := 2299848, hi := 4599693, k := 2850013454015, N0 := 42962709637103315078683874641985265985, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (2644177, 1), (13058701, 1), (128029146564766669, 1)], hprime := hprime_8126, heq := rfl },
  { C := 3380195, D := 1824768, P := 1939036877539, Q := 1795933950720, lo := 2300973, hi := 4601944, k := 2848501925815, N0 := 42959165489615601001171925127063795785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1781429213751424466148535149370259, 1)], hprime := hprime_8127, heq := rfl },
  { C := 3380195, D := 1824768, P := 1938996885647, Q := 1795896910080, lo := 2301537, hi := 4603070, k := 2847746161715, N0 := 42957393470693266718135865582553793485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (20249, 1), (2777993, 1), (161480279179, 1), (196108508413, 1)], hprime := hprime_8128, heq := rfl },
  { C := 3380195, D := 1824768, P := 1938976889701, Q := 1795878389760, lo := 2301818, hi := 4603633, k := 2847368279665, N0 := 42956507474937480265547814613536475535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (53, 1), (2417, 1), (88340267, 1), (21336814560814131641, 1)], hprime := hprime_8129, heq := rfl },
  { C := 3380195, D := 1824768, P := 1938516982943, Q := 1795452422400, lo := 2308318, hi := 4616633, k := 2838676992515, N0 := 42936132094344438619138742121871871485, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (263, 1), (294341885551254968926198312111, 1)], hprime := hprime_8130, heq := rfl },
  { C := 3380195, D := 1824768, P := 1802264606899, Q := 1669254961920, lo := 23094265, hi := 46188527, k := 263788703815, N0 := 37112536431616412302577192456061177785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (197, 1), (439, 1), (51829, 1), (164267, 1), (298594242222429473, 1)], hprime := hprime_8131, heq := rfl },
  { C := 3380195, D := 1824768, P := 1938436999159, Q := 1795378341120, lo := 2309453, hi := 4618902, k := 2837165464315, N0 := 42932589043287179656025096865965057285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (31783216019299259, 1), (56014694721192901, 1)], hprime := hprime_8132, heq := rfl },
  { C := 3380195, D := 1824768, P := 1938377011321, Q := 1795322780160, lo := 2310304, hi := 4620606, k := 2836031818165, N0 := 42929931850931900256199714546698729035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (3257, 1), (53932861439, 1), (533393980983933557, 1)], hprime := hprime_8133, heq := rfl },
  { C := 3380195, D := 1824768, P := 1938337019429, Q := 1795285739520, lo := 2310872, hi := 4621742, k := 2835276054065, N0 := 42928160435046316286082722344646787535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (601, 1), (21383, 1), (10655370417606588241291271, 1)], hprime := hprime_8134, heq := rfl },
  { C := 3380195, D := 1824768, P := 1938317023483, Q := 1795267219200, lo := 2311157, hi := 4622310, k := 2834898172015, N0 := 42927274740808904989954205046858499985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (98627, 1), (13594193, 1), (189670049331748611407, 1)], hprime := hprime_8135, heq := rfl },
  { C := 3380195, D := 1824768, P := 1938217043753, Q := 1795174617600, lo := 2312579, hi := 4625154, k := 2833008761765, N0 := 42922846406675655398611406590293894235, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (229, 1), (10639, 1), (20483, 1), (6372647, 1), (105602855069123, 1)], hprime := hprime_8136, heq := rfl },
  { C := 3380195, D := 1824768, P := 1938197047807, Q := 1795156097280, lo := 2312863, hi := 4625724, k := 2832630879715, N0 := 42921960767259766858202804505456339485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61050421, 1), (29154367495514439587251859, 1)], hprime := hprime_8137, heq := rfl },
  { C := 3380195, D := 1824768, P := 1938077072131, Q := 1795044975360, lo := 2314573, hi := 4629143, k := 2830363587415, N0 := 42916647122639765260770895241758575785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (111623, 1), (1226426359301090876888232841, 1)], hprime := hprime_8138, heq := rfl },
  { C := 3380195, D := 1824768, P := 1938017084293, Q := 1794989414400, lo := 2315429, hi := 4630854, k := 2829229941265, N0 := 42913990423678190662424749839048842735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (293603, 1), (55578305897, 1), (570968925606769, 1)], hprime := hprime_8139, heq := rfl },
  { C := 3380195, D := 1824768, P := 1802224615007, Q := 1669217921280, lo := 23160107, hi := 46320211, k := 263032939715, N0 := 37110889405765961060947818439221959485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (566280499, 1), (18238798363992197483489, 1)], hprime := hprime_8140, heq := rfl },
  { C := 3380195, D := 1824768, P := 1937737141049, Q := 1794730129920, lo := 2319431, hi := 4638859, k := 2823939592565, N0 := 42901593582484377191921056349926289035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (491, 1), (3280795013129, 1), (18104883510433471, 1)], hprime := hprime_8141, heq := rfl },
  { C := 3380195, D := 1824768, P := 1937717145103, Q := 1794711609600, lo := 2319718, hi := 4639432, k := 2823561710515, N0 := 42900708162354579674392115116891665485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1789, 1), (335109059, 1), (2829326593, 1), (36165927437, 1)], hprime := hprime_8142, heq := rfl },
  { C := 3380195, D := 1824768, P := 1937597169427, Q := 1794600487680, lo := 2321438, hi := 4642873, k := 2821294418215, N0 := 42895395833451124214238170964011488985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (919, 1), (294111437, 1), (286133134899932776031, 1)], hprime := hprime_8143, heq := rfl },
  { C := 3380195, D := 1824768, P := 1937537181589, Q := 1794544926720, lo := 2322299, hi := 4644596, k := 2820160772065, N0 := 42892739792347822684531008116710549535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (111791, 1), (1847800937, 1), (8610621467206055027, 1)], hprime := hprime_8144, heq := rfl },
  { C := 3380195, D := 1824768, P := 1937497189697, Q := 1794507886080, lo := 2322874, hi := 4645745, k := 2819405007965, N0 := 42890969143963557294492828895968867235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (1637, 1), (160621, 1), (228311177, 1), (262193530776857, 1)], hprime := hprime_8145, heq := rfl },
  { C := 3380195, D := 1824768, P := 1937317226183, Q := 1794341203200, lo := 2325463, hi := 4650924, k := 2816004069515, N0 := 42883001678511925774010322909474842485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6317, 1), (8582375381, 1), (32800429295176231207, 1)], hprime := hprime_8146, heq := rfl },
  { C := 3380195, D := 1824768, P := 1937237242399, Q := 1794267121920, lo := 2326616, hi := 4653229, k := 2814492541315, N0 := 42879460820315577039693286171597340285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (419, 1), (5527, 1), (46415263, 1), (870651084641871919, 1)], hprime := hprime_8147, heq := rfl },
  { C := 3380195, D := 1824768, P := 1937177254561, Q := 1794211560960, lo := 2327482, hi := 4654960, k := 2813358895165, N0 := 42876805272605980311465360240852996035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (16231, 1), (381559, 1), (180834944737, 1), (1587617272433, 1)], hprime := hprime_8148, heq := rfl },
  { C := 3380195, D := 1824768, P := 1937117266723, Q := 1794156000000, lo := 2328348, hi := 4656692, k := 2812225249015, N0 := 42874149807128667716817307129534750985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1283, 1), (753023, 1), (1840235299713018622595471, 1)], hprime := hprime_8149, heq := rfl },
  { C := 3380195, D := 1824768, P := 1937017286993, Q := 1794063398400, lo := 2329793, hi := 4659583, k := 2810335838765, N0 := 42869724214071555911470269320506785235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1559, 1), (1140295231544901333012112272071, 1)], hprime := hprime_8150, heq := rfl },
  { C := 3380195, D := 1824768, P := 1936877315371, Q := 1793933756160, lo := 2331819, hi := 4663636, k := 2807690664415, N0 := 42863528767542258674023822878522762785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (5175721, 1), (11842183875994199045428351, 1)], hprime := hprime_8151, heq := rfl },
  { C := 3380195, D := 1824768, P := 1936837323479, Q := 1793896715520, lo := 2332399, hi := 4664795, k := 2806934900315, N0 := 42861758722194743596904711000239141285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (6416570228275126270990120444267, 1)], hprime := hprime_8152, heq := rfl },
  { C := 3380195, D := 1824768, P := 1936637364019, Q := 1793711512320, lo := 2335302, hi := 4670601, k := 2803156079815, N0 := 42852909043672395768508303738328361785, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (15807709, 1), (399939232477, 1), (1295300006339, 1)], hprime := hprime_8153, heq := rfl },
  { C := 3380195, D := 1824768, P := 1802104639331, Q := 1669106799360, lo := 23359923, hi := 46719843, k := 260765647415, N0 := 37105948547500698358939357240507235785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1538708212627024605388320847626259, 1)], hprime := hprime_8154, heq := rfl },
  { C := 3380195, D := 1824768, P := 1936397412667, Q := 1793489268480, lo := 2338796, hi := 4677589, k := 2798621495215, N0 := 42842290635519079000270749708951547985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (1272748051, 1), (4142028428160124562297, 1)], hprime := hprime_8155, heq := rfl },
  { C := 3380195, D := 1824768, P := 1936237445099, Q := 1793341105920, lo := 2341132, hi := 4682261, k := 2795598438815, N0 := 42835212427703837897711249862043442785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (2822933, 1), (2747752462478310556942787, 1)], hprime := hprime_8156, heq := rfl },
  { C := 3380195, D := 1824768, P := 1936097473477, Q := 1793211463680, lo := 2343180, hi := 4686356, k := 2792953264465, N0 := 42829019475553826045520945609317762735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 2), (487, 1), (3621532890435862678971345421, 1)], hprime := hprime_8157, heq := rfl },
  { C := 3380195, D := 1824768, P := 1802044651493, Q := 1669051238400, lo := 23461140, hi := 46922277, k := 259632001265, N0 := 37103478241716493208304935870289022735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (445537, 1), (51542891577216439110249991, 1)], hprime := hprime_8158, heq := rfl },
  { C := 3380195, D := 1824768, P := 1935797534287, Q := 1792933658880, lo := 2347581, hi := 4695159, k := 2787285033715, N0 := 42815750371395676430267961995336457485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (32038470979, 1), (72630657228727921007, 1)], hprime := hprime_8159, heq := rfl },
  { C := 3380195, D := 1824768, P := 1935677558611, Q := 1792822536960, lo := 2349347, hi := 4698690, k := 2785017741415, N0 := 42810443305358405519225878285726629785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2230650680303, 1), (795849400781396228653, 1)], hprime := hprime_8160, heq := rfl },
  { C := 3380195, D := 1824768, P := 1802024655547, Q := 1669032718080, lo := 23495076, hi := 46990148, k := 259254119215, N0 := 37102654824728932410000100484533195985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (118037, 1), (2371961, 1), (6112689288868960573, 1)], hprime := hprime_8161, heq := rfl },
  { C := 3380195, D := 1824768, P := 1935637566719, Q := 1792785496320, lo := 2349936, hi := 4699868, k := 2784261977315, N0 := 42808674356441345556505070666457664285, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (3919, 1), (19489, 1), (566886137924466966230489, 1)], hprime := hprime_8162, heq := rfl },
  { C := 3380195, D := 1824768, P := 1935617570773, Q := 1792766976000, lo := 2350230, hi := 4700458, k := 2783884095265, N0 := 42807789895688196264074645660060864735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2878867, 1), (616614791780856146345313767, 1)], hprime := hprime_8163, heq := rfl },
  { C := 3380195, D := 1824768, P := 1935577578881, Q := 1792729935360, lo := 2350820, hi := 4701637, k := 2783128331165, N0 := 42806021001592659057073753253742632035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (367, 1), (252913, 1), (34832617, 1), (32295748223343911, 1)], hprime := hprime_8164, heq := rfl },
  { C := 3380195, D := 1824768, P := 1935377619421, Q := 1792544732160, lo := 2353773, hi := 4707543, k := 2779349510665, N0 := 42797177079330200579268443351658796535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (183037, 1), (1385131252823917717531514951, 1)], hprime := hprime_8165, heq := rfl },
  { C := 3380195, D := 1824768, P := 1935337627529, Q := 1792507691520, lo := 2354365, hi := 4708726, k := 2778593746565, N0 := 42795408404520754395147211797143495035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (102611, 1), (10753343, 1), (84648426440732541007, 1)], hprime := hprime_8166, heq := rfl },
  { C := 3380195, D := 1824768, P := 1935197655907, Q := 1792378049280, lo := 2356438, hi := 4712872, k := 2775948572215, N0 := 42789218330500687218252456224331286985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (981330145246751, 1), (1808139553574933389, 1)], hprime := hprime_8167, heq := rfl },
  { C := 3380195, D := 1824768, P := 1935097676177, Q := 1792285447680, lo := 2357921, hi := 4715838, k := 2774059161965, N0 := 42784797123165395870498635451361945235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (156679, 1), (3703766162939, 1), (5262253039249, 1)], hprime := hprime_8168, heq := rfl },
  { C := 3380195, D := 1824768, P := 1935017692393, Q := 1792211366400, lo := 2359109, hi := 4718214, k := 2772547633765, N0 := 42781260321761731059455324471838670235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (13337, 1), (713149, 1), (186521062025727131844853, 1)], hprime := hprime_8169, heq := rfl },
  { C := 3380195, D := 1824768, P := 1801964667709, Q := 1668977157120, lo := 23597479, hi := 47194954, k := 258120473065, N0 := 37100184628587772770805509540216448535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1538469194633538161758470227668109, 1)], hprime := hprime_8170, heq := rfl },
  { C := 3380195, D := 1824768, P := 1934737749149, Q := 1791952081920, lo := 2363277, hi := 4726551, k := 2767257285065, N0 := 42768882668100882090921955515472596535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9730427789, 1), (182267276489541213491681, 1)], hprime := hprime_8171, heq := rfl },
  { C := 3380195, D := 1824768, P := 1934677761311, Q := 1791896520960, lo := 2364172, hi := 4728341, k := 2766123638915, N0 := 42766230546736457595188730394149052285, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (67, 1), (2593, 1), (5281, 1), (99044849, 1), (89934969468893, 1)], hprime := hprime_8172, heq := rfl },
  { C := 3380195, D := 1824768, P := 1934537789689, Q := 1791766878720, lo := 2366264, hi := 4732525, k := 2763478464565, N0 := 42760042583345016513510710519940057035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (228139, 1), (3685501, 1), (301270602381812466833, 1)], hprime := hprime_8173, heq := rfl },
  { C := 3380195, D := 1824768, P := 1934297838337, Q := 1791544634880, lo := 2369859, hi := 4739715, k := 2758943879965, N0 := 42749435687711478446455351210217131235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4933, 1), (6589932040177, 1), (54531955120218029, 1)], hprime := hprime_8174, heq := rfl },
  { C := 3380195, D := 1824768, P := 1934237850499, Q := 1791489073920, lo := 2370760, hi := 4741516, k := 2757810233815, N0 := 42746784169383804263641193431351647785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (307, 1), (8240093, 1), (24162824275371467742521, 1)], hprime := hprime_8175, heq := rfl },
  { C := 3380195, D := 1824768, P := 1934117874823, Q := 1791377952000, lo := 2372563, hi := 4745123, k := 2755542941515, N0 := 42741481379425308298752496331898978485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (253200328067446511055670722620177, 1)], hprime := hprime_8176, heq := rfl },
  { C := 3380195, D := 1824768, P := 1934077882931, Q := 1791340911360, lo := 2373165, hi := 4746327, k := 2754787177415, N0 := 42739713855867839984749484249349065785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (7503211, 1), (3872285316870046395728029, 1)], hprime := hprime_8177, heq := rfl },
  { C := 3380195, D := 1824768, P := 1934017895093, Q := 1791285350400, lo := 2374068, hi := 4748134, k := 2753653531265, N0 := 42737062639058540958394860141712612735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (859, 1), (734260520359, 1), (41937183396709507, 1)], hprime := hprime_8178, heq := rfl },
  { C := 3380195, D := 1824768, P := 1933937911309, Q := 1791211269120, lo := 2375274, hi := 4750545, k := 2752142003065, N0 := 42733527811229695353268496828415718535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (439, 1), (743, 1), (294981161627, 1), (18417635137454471, 1)], hprime := hprime_8179, heq := rfl },
  { C := 3380195, D := 1824768, P := 1933837931579, Q := 1791118667520, lo := 2376783, hi := 4753563, k := 2750252592815, N0 := 42729109482024348680810224735359848785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (349, 1), (631, 1), (1019, 1), (1128001209427446057966917, 1)], hprime := hprime_8180, heq := rfl },
  { C := 3380195, D := 1824768, P := 1801844692033, Q := 1668866035200, lo := 23805007, hi := 47610011, k := 255853180765, N0 := 37095244483002305893155946109861251235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (197, 1), (2099, 1), (317104157, 1), (1675916324789497837, 1)], hprime := hprime_8181, heq := rfl },
  { C := 3380195, D := 1824768, P := 1933537992389, Q := 1790840862720, lo := 2381322, hi := 4762641, k := 2744584362065, N0 := 42715855864946377556433288779960559535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (311, 1), (27409, 1), (394309872704504897773933, 1)], hprime := hprime_8182, heq := rfl },
  { C := 3380195, D := 1824768, P := 1933478004551, Q := 1790785301760, lo := 2382232, hi := 4764462, k := 2743450715915, N0 := 42713205388227635732297520047158999285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (18679, 1), (1554502556680755474000821461, 1)], hprime := hprime_8183, heq := rfl },
  { C := 3380195, D := 1824768, P := 1933418016713, Q := 1790729740800, lo := 2383143, hi := 4766283, k := 2742317069765, N0 := 42710554993741178041741624133783538235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (479, 1), (262127, 1), (12863209123, 1), (156658263345253, 1)], hprime := hprime_8184, heq := rfl },
  { C := 3380195, D := 1824768, P := 1933398020767, Q := 1790711220480, lo := 2383447, hi := 4766891, k := 2741939187715, N0 := 42709671547186199730129630566975295485, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (191, 1), (24595986604503551563174147577, 1)], hprime := hprime_8185, heq := rfl },
  { C := 3380195, D := 1824768, P := 1933338032929, Q := 1790655659520, lo := 2384359, hi := 4768714, k := 2740805541565, N0 := 42707021262342787551013565079501300035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (743, 1), (35575285862251063598860387789, 1)], hprime := hprime_8186, heq := rfl },
  { C := 3380195, D := 1824768, P := 1933278045091, Q := 1790600098560, lo := 2385271, hi := 4770540, k := 2739671895415, N0 := 42704371059731659505477372411453403785, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (2447933, 1), (6521089, 1), (2263963022882764543, 1)], hprime := hprime_8187, heq := rfl },
  { C := 3380195, D := 1824768, P := 1933178065361, Q := 1790507496960, lo := 2386794, hi := 4773585, k := 2737782485165, N0 := 42699954238118188615316768674542686035, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (381481, 1), (70683727813, 1), (1601636392658333, 1)], hprime := hprime_8188, heq := rfl },
  { C := 3380195, D := 1824768, P := 1932978105901, Q := 1790322293760, lo := 2389846, hi := 4779688, k := 2734003664665, N0 := 42691121280160281281494501362605410535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (241, 1), (1277, 1), (1321, 1), (38535508529884290413369, 1)], hprime := hprime_8189, heq := rfl },
  { C := 3380195, D := 1824768, P := 1932878126171, Q := 1790229692160, lo := 2391375, hi := 4782747, k := 2732114254415, N0 := 42686705143815844837832837787578852785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (33472095197, 1), (4067982890451479304419, 1)], hprime := hprime_8190, heq := rfl },
  { C := 3380195, D := 1824768, P := 188473707167, Q := 174564149760, lo := 2392682, hi := 4785361, k := 266261153795, N0 := 405868398123824586618567129273284605, pe := [(5, 1), (7, 1), (13, 1), (107, 1), (191, 1), (670711, 1), (7043401, 1), (9239295388935233, 1)], hprime := hprime_8191, heq := rfl },
  { C := 3380195, D := 1824768, P := 1932618178873, Q := 1789988928000, lo := 2395360, hi := 4790717, k := 2727201787765, N0 := 42675224258340003820850859145049092235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (157, 1), (467813, 1), (1853417480870384599265533, 1)], hprime := hprime_8192, heq := rfl },
  { C := 3380195, D := 1824768, P := 1801744712303, Q := 1668773433600, lo := 23980778, hi := 47961553, k := 253963770515, N0 := 37091127946279729458830921310589445485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (24133712189, 1), (1044789525733071537191, 1)], hprime := hprime_8193, heq := rfl },
  { C := 3380195, D := 1824768, P := 1932438215359, Q := 1789822245120, lo := 2398128, hi := 4796252, k := 2723800849315, N0 := 42667276857565700893857321098523272285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (252760740840411722957597944957337, 1)], hprime := hprime_8194, heq := rfl },
  { C := 3380195, D := 1824768, P := 1932218259953, Q := 1789618521600, lo := 2401520, hi := 4803036, k := 2719644146765, N0 := 42657564372791692282396997945755149235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (16661, 1), (106171444024640429869059061949, 1)], hprime := hprime_8195, heq := rfl },
  { C := 3380195, D := 1824768, P := 1932078288331, Q := 1789488879360, lo := 2403683, hi := 4807364, k := 2716998972415, N0 := 42651384276288766646526811129976310785, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (495433, 1), (718154013503, 1), (216130225177067, 1)], hprime := hprime_8196, heq := rfl },
  { C := 3380195, D := 1824768, P := 1932038296439, Q := 1789451838720, lo := 2404302, hi := 4808602, k := 2716243208315, N0 := 42649618616663072027000916287751313285, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (107, 1), (22343, 1), (1002017, 1), (17169556498227572489, 1)], hprime := hprime_8197, heq := rfl },
  { C := 3380195, D := 1824768, P := 1931618381573, Q := 1789062912000, lo := 2410823, hi := 4821643, k := 2708307685265, N0 := 42631081397159569439705607765655834735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (76861923207023536567904890093043, 1)], hprime := hprime_8198, heq := rfl },
  { C := 3380195, D := 1824768, P := 1931498405897, Q := 1788951790080, lo := 2412693, hi := 4825383, k := 2706040392965, N0 := 42625785788820554474125803562749162235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (103976743273824089166190932084617, 1)], hprime := hprime_8199, heq := rfl },
  { C := 3380195, D := 1824768, P := 1931438418059, Q := 1788896229120, lo := 2413629, hi := 4827256, k := 2704906746815, N0 := 42623138107999473191705710690434974785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (151, 1), (1373, 1), (14197, 1), (5509187966652476205521, 1)], hprime := hprime_8200, heq := rfl },
  { C := 3380195, D := 1824768, P := 1931418422113, Q := 1788877708800, lo := 2413942, hi := 4827880, k := 2704528864765, N0 := 42622255565999620349472318137313823235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3209, 1), (550781628075759355144987892521, 1)], hprime := hprime_8201, heq := rfl },
  { C := 3380195, D := 1824768, P := 1931238458599, Q := 1788711025920, lo := 2416756, hi := 4833509, k := 2701127926315, N0 := 42614313099162365437271149256353955285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (38216510777, 1), (46239932705052091015567, 1)], hprime := hprime_8202, heq := rfl },
  { C := 3380195, D := 1824768, P := 1931138478869, Q := 1788618424320, lo := 2418322, hi := 4836642, k := 2699238516065, N0 := 42609900937378328783303338620255525535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3329, 1), (19619219, 1), (27053767169345312609959, 1)], hprime := hprime_8203, heq := rfl },
  { C := 3380195, D := 1824768, P := 1931078491031, Q := 1788562863360, lo := 2419263, hi := 4838523, k := 2698104869915, N0 := 42607253749950952302362482664497933285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (5209, 1), (11376163492171, 1), (1028130152675489, 1)], hprime := hprime_8204, heq := rfl },
  { C := 3380195, D := 1824768, P := 1930998507247, Q := 1788488782080, lo := 2420519, hi := 4841035, k := 2696593341715, N0 := 42603724294631336757787810220372853485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (26407, 1), (66902328563037988945117664777, 1)], hprime := hprime_8205, heq := rfl },
  { C := 3380195, D := 1824768, P := 188455192141, Q := 174547000320, lo := 2420633, hi := 4841263, k := 263160804025, N0 := 405788657777079453013249935467138375, pe := [(5, 3), (7, 1), (51949, 1), (390083, 1), (22885354014204571520003, 1)], hprime := hprime_8206, heq := rfl },
  { C := 3380195, D := 1824768, P := 1930938519409, Q := 1788433221120, lo := 2421462, hi := 4842921, k := 2695459695565, N0 := 42601077299079289921866657509942826035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (983, 1), (1797131256197965029041989058023, 1)], hprime := hprime_8207, heq := rfl },
  { C := 3380195, D := 1824768, P := 1930538600489, Q := 1788062814720, lo := 2427767, hi := 4855532, k := 2687902054565, N0 := 42583432763557349984989055936854067035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (192667, 1), (47913574067, 1), (14714453831171837, 1)], hprime := hprime_8208, heq := rfl },
  { C := 3380195, D := 1824768, P := 1930338641029, Q := 1787877611520, lo := 2430933, hi := 4861864, k := 2684123234065, N0 := 42574611866334448909548135474078007535, pe := [(5, 1), (7, 3), (13, 1), (31, 1), (53, 1), (149, 1), (6311, 1), (86243, 1), (118033, 1), (276839, 1), (438597989, 1)], hprime := hprime_8209, heq := rfl },
  { C := 3380195, D := 1824768, P := 1930178673461, Q := 1787729448960, lo := 2433473, hi := 4866943, k := 2681100177665, N0 := 42567555806414401117834381659265953535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (415651, 1), (10803363134393, 1), (13555191140347, 1)], hprime := hprime_8210, heq := rfl },
  { C := 3380195, D := 1824768, P := 1930118685623, Q := 1787673888000, lo := 2434427, hi := 4868850, k := 2679966531515, N0 := 42564909934703570774171490814325948485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (18757, 1), (2402231497, 1), (471963186656408177, 1)], hprime := hprime_8211, heq := rfl },
  { C := 3380195, D := 1824768, P := 1930038701839, Q := 1787599806720, lo := 2435699, hi := 4871396, k := 2678455003315, N0 := 42561382233672683412634105184624318285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7297, 1), (241871173252034923293691400447, 1)], hprime := hprime_8212, heq := rfl },
  { C := 3380195, D := 1824768, P := 3272270803, Q := 3030773760, lo := 2437384, hi := 4874766, k := 4538028775, N0 := 122343855590714028776616123116825, pe := [(5, 2), (7, 1), (141368967239, 1), (4945270237779498001, 1)], hprime := hprime_8213, heq := rfl },
  { C := 3380195, D := 1824768, P := 1929918726163, Q := 1787488684800, lo := 2437611, hi := 4875220, k := 2676187711015, N0 := 42556090956233966148927602804825536985, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (298711381168393, 1), (29102255842959841, 1)], hprime := hprime_8214, heq := rfl },
  { C := 3380195, D := 1824768, P := 1929738762649, Q := 1787322001920, lo := 2440485, hi := 4880968, k := 2672786772565, N0 := 42548154656818021255216895380823109035, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (33290291141752390280234955446053, 1)], hprime := hprime_8215, heq := rfl },
  { C := 3380195, D := 1824768, P := 1929698770757, Q := 1787284961280, lo := 2441125, hi := 4882247, k := 2672031008465, N0 := 42546391135231714108767693843676690735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (162595819, 1), (1402741591, 1), (68455755954857, 1)], hprime := hprime_8216, heq := rfl },
  { C := 3380195, D := 1824768, P := 1929638782919, Q := 1787229400320, lo := 2442085, hi := 4884168, k := 2670897362315, N0 := 42543745921379156833743785554145479285, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (3079, 1), (3118697, 1), (1381382493054477780821, 1)], hprime := hprime_8217, heq := rfl },
  { C := 3380195, D := 1824768, P := 1929518807243, Q := 1787118278400, lo := 2444008, hi := 4888013, k := 2668630070015, N0 := 42538455740370894684435587433361353985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1091, 1), (2203, 1), (3042913, 1), (11018951, 1), (21888974654461, 1)], hprime := hprime_8218, heq := rfl },
  { C := 3380195, D := 1824768, P := 1929398831567, Q := 1787007156480, lo := 2445934, hi := 4891866, k := 2666362777715, N0 := 42533165888291769069446880590281625485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (18947, 1), (20719, 1), (26606831759, 1), (168864374114197, 1)], hprime := hprime_8219, heq := rfl },
  { C := 3380195, D := 1824768, P := 1929378835621, Q := 1786988636160, lo := 2446256, hi := 4892508, k := 2665984895665, N0 := 42532284278257803074452046657322931535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (218651, 1), (62833259231, 1), (128377935146813489, 1)], hprime := hprime_8220, heq := rfl },
  { C := 3380195, D := 1824768, P := 1929318847783, Q := 1786933075200, lo := 2447220, hi := 4894437, k := 2664851249515, N0 := 42529639502977427845187460071397582485, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (67, 1), (41269, 1), (27731786691215341390191391, 1)], hprime := hprime_8221, heq := rfl },
  { C := 3380195, D := 1824768, P := 1929218868053, Q := 1786840473600, lo := 2448830, hi := 4897656, k := 2662961839265, N0 := 42525231726915211648812866471357776735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (31837879, 1), (7912564344391391434104613, 1)], hprime := hprime_8222, heq := rfl },
  { C := 3380195, D := 1824768, P := 1929098892377, Q := 1786729351680, lo := 2450764, hi := 4901525, k := 2660694546965, N0 := 42519942697158927369622887822539040235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (832022199114209, 1), (68361061326139991, 1)], hprime := hprime_8223, heq := rfl },
  { C := 3380195, D := 1824768, P := 1801444773113, Q := 1668495628800, lo := 24524142, hi := 49048280, k := 248295539765, N0 := 37078779706650069048853727236542348235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (53020054346843886047250212325341, 1)], hprime := hprime_8224, heq := rfl },
  { C := 3380195, D := 1824768, P := 1928918928863, Q := 1786562668800, lo := 2453672, hi := 4907340, k := 2657293608515, N0 := 42512009769266631952686965995006679485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (571, 1), (7970659187, 1), (387341493350195206607, 1)], hprime := hprime_8225, heq := rfl },
  { C := 3380195, D := 1824768, P := 1928838945079, Q := 1786488587520, lo := 2454966, hi := 4909930, k := 2655782080315, N0 := 42508484261096654819946188883334361285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1621, 1), (26820831835111, 1), (40544607004928189, 1)], hprime := hprime_8226, heq := rfl },
  { C := 3380195, D := 1824768, P := 1928778957241, Q := 1786433026560, lo := 2455938, hi := 4911874, k := 2654648434165, N0 := 42505840225906836792900457672243905035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (103684161007688250644340129214777, 1)], hprime := hprime_8227, heq := rfl },
  { C := 3380195, D := 1824768, P := 1801424777167, Q := 1668477108480, lo := 24561249, hi := 49122496, k := 247917657715, N0 := 37077956563770122029148467915540185485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (252210253, 1), (68131384037, 1), (12782639350057, 1)], hprime := hprime_8228, heq := rfl },
  { C := 3380195, D := 1824768, P := 1928499013997, Q := 1786173742080, lo := 2460485, hi := 4920968, k := 2649358085465, N0 := 42493502482314553988465363744011309735, pe := [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (83243, 1), (187277, 1), (423481, 1), (11190383, 1), (66071933, 1)], hprime := hprime_8229, heq := rfl },
  { C := 3380195, D := 1824768, P := 1928479018051, Q := 1786155221760, lo := 2460811, hi := 4921619, k := 2648980203415, N0 := 42492621283442008661369893908183111785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1493, 1), (38071917863450125239045150073, 1)], hprime := hprime_8230, heq := rfl },
  { C := 3380195, D := 1824768, P := 1928439026159, Q := 1786118181120, lo := 2461462, hi := 4922921, k := 2648224439315, N0 := 42490858913107679385038911843002082285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (3574055765843743100907114855163, 1)], hprime := hprime_8231, heq := rfl },
  { C := 3380195, D := 1824768, P := 1928379038321, Q := 1786062620160, lo := 2462440, hi := 4924876, k := 2647090793165, N0 := 42488215426133088915192332761418954035, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (383, 1), (44531, 1), (56519, 1), (37301771128614775043, 1)], hprime := hprime_8232, heq := rfl },
  { C := 3380195, D := 1824768, P := 1928199074807, Q := 1785895937280, lo := 2465377, hi := 4930752, k := 2643689854715, N0 := 42480285458603022307131832433226164485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (15289, 1), (16831, 1), (452329, 1), (30133273, 1), (38633768101, 1)], hprime := hprime_8233, heq := rfl },
  { C := 3380195, D := 1824768, P := 1928139086969, Q := 1785840376320, lo := 2466358, hi := 4932713, k := 2642556208565, N0 := 42477642300557568371604744629347433035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (991, 1), (2633, 1), (34211, 1), (21608406481, 1), (913187827333, 1)], hprime := hprime_8234, heq := rfl },
  { C := 3380195, D := 1824768, P := 1928079099131, Q := 1785784815360, lo := 2467340, hi := 4934677, k := 2641422562415, N0 := 42474999224744398569657529644894800785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1761351823543205414458118583657259, 1)], hprime := hprime_8235, heq := rfl },
  { C := 3380195, D := 1824768, P := 1927939127509, Q := 1785655173120, lo := 2469634, hi := 4939265, k := 2638777388065, N0 := 42468832367639218440146866756717933535, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (2339, 1), (4051, 1), (22907, 1), (27136334582209039717, 1)], hprime := hprime_8236, heq := rfl },
  { C := 3380195, D := 1824768, P := 1927779159941, Q := 1785507010560, lo := 2472261, hi := 4944520, k := 2635754331665, N0 := 42461785079162811563619547014023127535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4003, 1), (11867, 1), (121007, 1), (306319013724772926187, 1)], hprime := hprime_8237, heq := rfl },
  { C := 3380195, D := 1824768, P := 1927719172103, Q := 1785451449600, lo := 2473248, hi := 4946493, k := 2634620685515, N0 := 42459142496743346563151568946127090485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1115449, 1), (1578462374600403712810964911, 1)], hprime := hprime_8238, heq := rfl },
  { C := 3380195, D := 1824768, P := 1927599196427, Q := 1785340327680, lo := 2475224, hi := 4950446, k := 2632353393215, N0 := 42453857578601268962955231268613313985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (149, 1), (407423078565109231170908924059, 1)], hprime := hprime_8239, heq := rfl },
  { C := 3380195, D := 1824768, P := 1927519212643, Q := 1785266246400, lo := 2476544, hi := 4953084, k := 2630841865015, N0 := 42450334482578293081890723526773238985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (887, 1), (25956182452591, 1), (76459140594640267, 1)], hprime := hprime_8240, heq := rfl },
  { C := 3380195, D := 1824768, P := 1927419232913, Q := 1785173644800, lo := 2478195, hi := 4956387, k := 2628952454765, N0 := 42445930818130283564509770898038393235, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (7964463420118396402702692677909, 1)], hprime := hprime_8241, heq := rfl },
  { C := 3380195, D := 1824768, P := 188418162089, Q := 174512701440, lo := 2478558, hi := 4957113, k := 256960104485, N0 := 405629200585594857953008862514378715, pe := [(5, 1), (7, 3), (563, 1), (2047637, 1), (11745204151, 1), (17467998821921, 1)], hprime := hprime_8242, heq := rfl },
  { C := 3380195, D := 1824768, P := 1927279261291, Q := 1785044002560, lo := 2480511, hi := 4961019, k := 2626307280415, N0 := 42439766071653729530215843708464738785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (18661, 1), (3252016978705173892186702411, 1)], hprime := hprime_8243, heq := rfl },
  { C := 3380195, D := 1824768, P := 59268490417, Q := 54894412800, lo := 2481061, hi := 4962120, k := 80747369485, N0 := 40135753121157572614785374610582515, pe := [(5, 1), (23, 1), (349006548879631066215524996613761, 1)], hprime := hprime_8244, heq := rfl },
  { C := 3380195, D := 1824768, P := 1927179281561, Q := 1784951400960, lo := 2482168, hi := 4964333, k := 2624417870165, N0 := 42435362955420947570034043209237221035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6444847, 1), (273041111460781246256929447, 1)], hprime := hprime_8245, heq := rfl },
  { C := 3380195, D := 1824768, P := 1927099297777, Q := 1784877319680, lo := 2483495, hi := 4966987, k := 2622906341965, N0 := 42431840626899290269048348448707405235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (701, 1), (811, 1), (3752999, 1), (18345373, 1), (44953212967037, 1)], hprime := hprime_8246, heq := rfl },
  { C := 3380195, D := 1824768, P := 1927039309939, Q := 1784821758720, lo := 2484492, hi := 4968980, k := 2621772695815, N0 := 42429198976445712115818929000973825785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (114197, 1), (4773479, 1), (3227660558298575688593, 1)], hprime := hprime_8247, heq := rfl },
  { C := 3380195, D := 1824768, P := 1926979322101, Q := 1784766197760, lo := 2485489, hi := 4970975, k := 2620639049665, N0 := 42426557408224418096169382372666345535, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (8923, 1), (349819, 1), (4237840424179837785929, 1)], hprime := hprime_8248, heq := rfl },
  { C := 3380195, D := 1824768, P := 1801244813653, Q := 1668310425600, lo := 24900379, hi := 49800756, k := 244516719265, N0 := 37070548689012019519700498123651216735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (69697, 1), (63197840135067801519305513, 1)], hprime := hprime_8249, heq := rfl },
  { C := 3380195, D := 1824768, P := 1926579403181, Q := 1784395791360, lo := 2492160, hi := 4984318, k := 2613081408665, N0 := 42408949054907496934435821347061234535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (677, 1), (11867, 1), (762721, 1), (15463130747, 1), (18559979873, 1)], hprime := hprime_8250, heq := rfl },
  { C := 3380195, D := 1824768, P := 1926379443721, Q := 1784210588160, lo := 2495511, hi := 4991018, k := 2609302588165, N0 := 42400146248787105246566921158026999035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (135249832529345301349517284671293, 1)], hprime := hprime_8251, heq := rfl },
  { C := 3380195, D := 1824768, P := 1926279463991, Q := 1784117986560, lo := 2497189, hi := 4994375, k := 2607413177915, N0 := 42395745188361426625881941144451961285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (3524239, 1), (71264232803467210783312783, 1)], hprime := hprime_8252, heq := rfl },
  { C := 3380195, D := 1824768, P := 1925979524801, Q := 1783840181760, lo := 2502240, hi := 5004477, k := 2601744947165, N0 := 42382543377622459656824881427495168035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (3391, 1), (6248351394287, 1), (1238031546244331, 1)], hprime := hprime_8253, heq := rfl },
  { C := 3380195, D := 1824768, P := 1925919536963, Q := 1783784620800, lo := 2503253, hi := 5006503, k := 2600611301015, N0 := 42379903262171518663753087942382106985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2971, 1), (591520830495069292241939382409, 1)], hprime := hprime_8254, heq := rfl },
  { C := 3380195, D := 1824768, P := 1925899541017, Q := 1783766100480, lo := 2503591, hi := 5007178, k := 2600233418965, N0 := 42379023241961712584635795184994664235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (883, 1), (78571, 1), (1732076525317, 1), (14624250468869, 1)], hprime := hprime_8255, heq := rfl },
  { C := 3380195, D := 1824768, P := 1925779565341, Q := 1783654978560, lo := 2505619, hi := 5011236, k := 2597966126665, N0 := 42373743312578205754951741885997572535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (13413381273439516361629704322639, 1)], hprime := hprime_8256, heq := rfl },
  { C := 3380195, D := 1824768, P := 1925739573449, Q := 1783617937920, lo := 2506296, hi := 5012590, k := 2597210362565, N0 := 42371983409212400486016944403599519035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (277, 1), (661, 1), (6367, 1), (1754063, 1), (5145336589836871, 1)], hprime := hprime_8257, heq := rfl },
  { C := 3380195, D := 1824768, P := 1925719577503, Q := 1783599417600, lo := 2506635, hi := 5013267, k := 2596832480515, N0 := 42371103471234878540479524465638175485, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (38543, 1), (26719283, 1), (2764613011, 1), (5185980559, 1)], hprime := hprime_8258, heq := rfl },
  { C := 3380195, D := 1824768, P := 1925619597773, Q := 1783506816000, lo := 2508330, hi := 5016657, k := 2594943070265, N0 := 42366703918401075702092212808208289735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (205103, 1), (80053739010921619377206809, 1)], hprime := hprime_8259, heq := rfl },
  { C := 3380195, D := 1824768, P := 1925479626151, Q := 1783377173760, lo := 2510707, hi := 5021411, k := 2592297895915, N0 := 42360544928184411018389382978461579285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (56664697956946099694861828708489, 1)], hprime := hprime_8260, heq := rfl },
  { C := 3380195, D := 1824768, P := 1925439634259, Q := 1783340133120, lo := 2511387, hi := 5022771, k := 2591542131815, N0 := 42358785298926219528054161560817189785, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (157, 1), (228328697311722912744074928463, 1)], hprime := hprime_8261, heq := rfl },
  { C := 3380195, D := 1824768, P := 1925419638313, Q := 1783321612800, lo := 2511727, hi := 5023451, k := 2591164249765, N0 := 42357905498002504471816529655232678235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (19766092667, 1), (88864107563191374504667, 1)], hprime := hprime_8262, heq := rfl },
  { C := 3380195, D := 1824768, P := 1925319658583, Q := 1783229011200, lo := 2513430, hi := 5026856, k := 2589274839515, N0 := 42353506630437736079928158159686952485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (117811, 1), (754577, 1), (15029579, 1), (1314516027247303, 1)], hprime := hprime_8263, heq := rfl },
  { C := 3380195, D := 1824768, P := 1925179686961, Q := 1783099368960, lo := 2515817, hi := 5031631, k := 2586629665165, N0 := 42347348599597719621323844556578066035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (113, 1), (1949, 1), (2137, 1), (6679, 1), (425533, 1), (57078378667201, 1)], hprime := hprime_8264, heq := rfl },
  { C := 3380195, D := 1824768, P := 1925139695069, Q := 1783062328320, lo := 2516500, hi := 5032997, k := 2585873901065, N0 := 42345589244447141909588199203687340535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (151, 1), (1272913, 1), (110069540310855029501321, 1)], hprime := hprime_8265, heq := rfl },
  { C := 3380195, D := 1824768, P := 1925079707231, Q := 1783006767360, lo := 2517525, hi := 5035047, k := 2584740254915, N0 := 42342950280248178786634625190539668285, pe := [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (16193, 1), (1326808093739, 1), (330873105042811, 1)], hprime := hprime_8266, heq := rfl },
  { C := 3380195, D := 1824768, P := 1924999723447, Q := 1782932686080, lo := 2518894, hi := 5037784, k := 2583228726715, N0 := 42339431789233114386042995336561148485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1092241, 1), (1607456703911702859385604279, 1)], hprime := hprime_8267, heq := rfl },
  { C := 3380195, D := 1824768, P := 1924899743717, Q := 1782840084480, lo := 2520606, hi := 5041210, k := 2581339316465, N0 := 42335033881044994219253140067653246735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (14051, 1), (33347, 1), (105065227, 1), (327162215863459, 1)], hprime := hprime_8268, heq := rfl },
  { C := 3380195, D := 1824768, P := 1924599804527, Q := 1782562279680, lo := 2525760, hi := 5051517, k := 2575671085715, N0 := 42321841527018702611881454584697861485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (39676517, 1), (3006397703, 1), (2101838189878627, 1)], hprime := hprime_8269, heq := rfl },
  { C := 3380195, D := 1824768, P := 1924579808581, Q := 1782543759360, lo := 2526104, hi := 5052205, k := 2575293203665, N0 := 42320962109845646845683229169768479535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1754964217700420769051761524767509, 1)], hprime := hprime_8270, heq := rfl },
  { C := 3380195, D := 1824768, P := 1924239877499, Q := 1782228913920, lo := 2531974, hi := 5063945, k := 2568869208815, N0 := 42306013415852529091171235046212672785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (56591752444071791872507721798389, 1)], hprime := hprime_8271, heq := rfl },
  { C := 3380195, D := 1824768, P := 1924219881553, Q := 1782210393600, lo := 2532320, hi := 5064637, k := 2568491326765, N0 := 42305134163144041592132755270135489235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (9151931, 1), (579115354034308335215449, 1)], hprime := hprime_8272, heq := rfl },
  { C := 3380195, D := 1824768, P := 1801004862301, Q := 1668088181760, lo := 25367505, hi := 50735007, k := 239982134665, N0 := 37060672673919860710554757873097980535, pe := [(5, 1), (7, 4), (13, 1), (23, 1), (53, 1), (4481, 1), (2162191, 1), (11595109, 1), (1734044509079, 1)], hprime := hprime_8273, heq := rfl },
  { C := 3380195, D := 1824768, P := 1923919942363, Q := 1781932588800, lo := 2537525, hi := 5075048, k := 2562823096015, N0 := 42291946468947184220953862887992391985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (924894023, 1), (4776259647455213481169, 1)], hprime := hprime_8274, heq := rfl },
  { C := 3380195, D := 1824768, P := 1923679991011, Q := 1781710344960, lo := 2541706, hi := 5083409, k := 2558288511415, N0 := 42281397793770812728448459731947699785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (311, 1), (2237, 1), (68521, 1), (207769, 1), (2220457, 1), (4689644977, 1)], hprime := hprime_8275, heq := rfl },
  { C := 3380195, D := 1824768, P := 1923520023443, Q := 1781562182400, lo := 2544501, hi := 5089000, k := 2555265455015, N0 := 42274366074606868476377060467261008985, pe := [(5, 1), (7, 1), (13, 3), (31, 1), (53, 1), (334611944053364803894688625301, 1)], hprime := hprime_8276, heq := rfl },
  { C := 3380195, D := 1824768, P := 1923440039659, Q := 1781488101120, lo := 2545902, hi := 5091800, k := 2553753926815, N0 := 42270850434310987373221021686720594785, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (5501, 1), (7649, 1), (45361, 1), (507643607, 1), (42072412531, 1)], hprime := hprime_8277, heq := rfl },
  { C := 3380195, D := 1824768, P := 1923380051821, Q := 1781432540160, lo := 2546953, hi := 5093903, k := 2552620280665, N0 := 42268213800026741368363844223979066535, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (33071261369480939498522288424553, 1)], hprime := hprime_8278, heq := rfl },
  { C := 3380195, D := 1824768, P := 1923340059929, Q := 1781395499520, lo := 2547654, hi := 5095305, k := 2551864516565, N0 := 42266456089521846328225655259610325035, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (23, 2), (41, 2), (53, 1), (241, 1), (68726017666765568413679, 1)], hprime := hprime_8279, heq := rfl },
  { C := 3380195, D := 1824768, P := 1923080112631, Q := 1781154735360, lo := 2552223, hi := 5104443, k := 2546952049915, N0 := 42255031862089773347776049201662913285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (907, 1), (52553, 1), (2440631750393, 1), (15062050888853, 1)], hprime := hprime_8280, heq := rfl },
  { C := 3380195, D := 1824768, P := 1923040120739, Q := 1781117694720, lo := 2552927, hi := 5105852, k := 2546196285815, N0 := 42253274425692492086237436302047835785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (863, 1), (511591, 1), (29775939971, 1), (1605816219011, 1)], hprime := hprime_8281, heq := rfl },
  { C := 3380195, D := 1824768, P := 1923020124793, Q := 1781099174400, lo := 2553280, hi := 5106557, k := 2545818403765, N0 := 42252395721199232144398108655477980235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (733, 1), (18246887818830325609255374943, 1)], hprime := hprime_8282, heq := rfl },
  { C := 3380195, D := 1824768, P := 1922840161279, Q := 1780932491520, lo := 2556456, hi := 5112909, k := 2542417465315, N0 := 42244487791921313335743523933479776285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6277, 1), (9704939, 1), (5463609149, 1), (5263301155997, 1)], hprime := hprime_8283, heq := rfl },
  { C := 3380195, D := 1824768, P := 1922800169387, Q := 1780895450880, lo := 2557163, hi := 5114323, k := 2541661701215, N0 := 42242730574810123097084571885667629985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (92195795529775359509989571648281, 1)], hprime := hprime_8284, heq := rfl },
  { C := 3380195, D := 1824768, P := 1922780173441, Q := 1780876930560, lo := 2557517, hi := 5115030, k := 2541283819165, N0 := 42241851979959908666685074664999240035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (3011, 1), (3803, 1), (21853477902616450231998839, 1)], hprime := hprime_8285, heq := rfl },
  { C := 3380195, D := 1824768, P := 1922680193711, Q := 1780784328960, lo := 2559286, hi := 5118570, k := 2539394408915, N0 := 42237459142762643403987376594034122285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (106271861411, 1), (16481329076631198314069, 1)], hprime := hprime_8286, heq := rfl },
  { C := 3380195, D := 1824768, P := 1922320266683, Q := 1780450963200, lo := 2565680, hi := 5131356, k := 2532592532015, N0 := 42221646820195023530612738385359979985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 2), (227, 1), (8560462993376323056703925957, 1)], hprime := hprime_8287, heq := rfl },
  { C := 3380195, D := 1824768, P := 1922240282899, Q := 1780376881920, lo := 2567105, hi := 5134207, k := 2531081003815, N0 := 42218133372760052656253308122848877785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (132851, 1), (4089289, 1), (3222546028511759791081, 1)], hprime := hprime_8288, heq := rfl },
  { C := 3380195, D := 1824768, P := 1922200291007, Q := 1780339841280, lo := 2567818, hi := 5135634, k := 2530325239715, N0 := 42216376703864089974793508204544059485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (54517, 1), (32111584893546447843203874067, 1)], hprime := hprime_8289, heq := rfl },
  { C := 3380195, D := 1824768, P := 1922120307223, Q := 1780265760000, lo := 2569246, hi := 5138490, k := 2528813711515, N0 := 42212863475715210123313738793835888485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (151, 1), (130253857222714250779595566201, 1)], hprime := hprime_8290, heq := rfl },
  { C := 3380195, D := 1824768, P := 188362617011, Q := 174461253120, lo := 2570884, hi := 5141765, k := 247659055175, N0 := 405390073553382145738630539734071225, pe := [(5, 2), (7, 1), (2901016211, 1), (798518359613305362214637, 1)], hprime := hprime_8291, heq := rfl },
  { C := 3380195, D := 1824768, P := 1922000331547, Q := 1780154638080, lo := 2571391, hi := 5142780, k := 2526546419215, N0 := 42207593907599504124693660742527295985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (182164987, 1), (110966400817, 1), (86585849467841, 1)], hprime := hprime_8292, heq := rfl },
  { C := 3380195, D := 1824768, P := 1921940343709, Q := 1780099077120, lo := 2572465, hi := 5144928, k := 2525412773065, N0 := 42204959246890077325753430946012148535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (191, 1), (4603, 1), (672923707, 1), (422608286202116317, 1)], hprime := hprime_8293, heq := rfl },
  { C := 3380195, D := 1824768, P := 1921900351817, Q := 1780062036480, lo := 2573182, hi := 5146361, k := 2524657008965, N0 := 42203202852101728422893207092460994235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2557, 1), (1887341, 1), (18510357109, 1), (19591254446333, 1)], hprime := hprime_8294, heq := rfl },
  { C := 3380195, D := 1824768, P := 1921540424789, Q := 1779728670720, lo := 2579650, hi := 5159297, k := 2517855132065, N0 := 42187396943652270968748648799022589535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (4639, 1), (193871, 1), (5510405192498680760437, 1)], hprime := hprime_8295, heq := rfl },
  { C := 3380195, D := 1824768, P := 1921520428843, Q := 1779710150400, lo := 2580010, hi := 5160018, k := 2517477250015, N0 := 42186518924428045473408261314336893985, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (1033, 1), (3752755159, 1), (9209579305107950213, 1)], hprime := hprime_8296, heq := rfl },
  { C := 3380195, D := 1824768, P := 1921480436951, Q := 1779673109760, lo := 2580731, hi := 5161460, k := 2516721485915, N0 := 42184762913390355860587443951440869285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (14633238267187, 1), (4122208024452754433, 1)], hprime := hprime_8297, heq := rfl },
  { C := 3380195, D := 1824768, P := 1921340465329, Q := 1779543467520, lo := 2583259, hi := 5166514, k := 2514076311565, N0 := 42178617162571436683244138049296130035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (809383, 1), (97291979, 1), (207582232058598191, 1)], hprime := hprime_8298, heq := rfl },
  { C := 3380195, D := 1824768, P := 1921220489653, Q := 1779432345600, lo := 2585429, hi := 5170855, k := 2511809019265, N0 := 42173349732495118157700753303066116735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (631, 1), (1187, 1), (220624297, 1), (364938276064867949, 1)], hprime := hprime_8299, heq := rfl },
  { C := 3380195, D := 1824768, P := 1921100513977, Q := 1779321223680, lo := 2587603, hi := 5175203, k := 2509541726965, N0 := 42168082631347936166476859834540500235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (311, 1), (724553, 1), (10049834539, 1), (110308527786371, 1)], hprime := hprime_8300, heq := rfl },
  { C := 3380195, D := 1824768, P := 1920940546409, Q := 1779173061120, lo := 2590508, hi := 5181014, k := 2506518670565, N0 := 42161060341485905898230877197379851035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (439, 1), (1752932569, 1), (2271927812249312983399, 1)], hprime := hprime_8301, heq := rfl },
  { C := 3380195, D := 1824768, P := 1920820570733, Q := 1779061939200, lo := 2592692, hi := 5185380, k := 2504251378265, N0 := 42155794007840042487085796710164493735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (249730718923254894624482667635227, 1)], hprime := hprime_8302, heq := rfl },
  { C := 3380195, D := 1824768, P := 1920740586949, Q := 1778987857920, lo := 2594150, hi := 5188296, k := 2502739850065, N0 := 42152283301481209398722127095190031535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (1849051, 1), (48407683, 1), (51526594781287487, 1)], hprime := hprime_8303, heq := rfl },
  { C := 3380195, D := 1824768, P := 1920640607219, Q := 1778895256320, lo := 2595974, hi := 5191946, k := 2500850439815, N0 := 42147895124113378372217222125037201785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (45388037, 1), (1327850637292300157175283, 1)], hprime := hprime_8304, heq := rfl },
  { C := 3380195, D := 1824768, P := 1920580619381, Q := 1778839695360, lo := 2597071, hi := 5194138, k := 2499716793665, N0 := 42145262327335725267754109568846969535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (1667, 1), (10274436488423, 1), (4436495520901463, 1)], hprime := hprime_8305, heq := rfl },
  { C := 3380195, D := 1824768, P := 1920520631543, Q := 1778784134400, lo := 2598168, hi := 5196332, k := 2498583147515, N0 := 42142629612790356296870869832082836485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (23537, 1), (126057288969980107769967923, 1)], hprime := hprime_8306, heq := rfl },
  { C := 3380195, D := 1824768, P := 1920140708569, Q := 1778432248320, lo := 2605140, hi := 5210276, k := 2491403388565, N0 := 42125957663619395472187398083693853035, pe := [(5, 1), (7, 1), (13, 3), (19, 1), (53, 1), (947, 1), (498749, 1), (1151834806929638208173, 1)], hprime := hprime_8307, heq := rfl },
  { C := 3380195, D := 1824768, P := 1920080720731, Q := 1778376687360, lo := 2606244, hi := 5212485, k := 2490269742415, N0 := 42123325552110776814223225689387780785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1746768631644651744317778382309259, 1)], hprime := hprime_8308, heq := rfl },
  { C := 3380195, D := 1824768, P := 1920040728839, Q := 1778339646720, lo := 2606981, hi := 5213959, k := 2489513978315, N0 := 42121570856789633338680373437309343285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (36334327118767189, 1), (48072883317455131, 1)], hprime := hprime_8309, heq := rfl },
  { C := 3380195, D := 1824768, P := 1919980741001, Q := 1778284085760, lo := 2608087, hi := 5216172, k := 2488380332165, N0 := 42118938882334821570015989075380103035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (249512389338792225171150078939487, 1)], hprime := hprime_8310, heq := rfl },
  { C := 3380195, D := 1824768, P := 1919900757217, Q := 1778210004480, lo := 2609564, hi := 5219124, k := 2486868803965, N0 := 42115429710978625641809945423026159235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (229, 1), (246012284430634140892481551811, 1)], hprime := hprime_8311, heq := rfl },
  { C := 3380195, D := 1824768, P := 1919740789649, Q := 1778061841920, lo := 2612522, hi := 5225041, k := 2483845747565, N0 := 42108411806838415831157179821924134035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (449, 1), (134102617998834227645621214229, 1)], hprime := hprime_8312, heq := rfl },
  { C := 3380195, D := 1824768, P := 1919680801811, Q := 1778006280960, lo := 2613633, hi := 5227264, k := 2482712101415, N0 := 42105780243545024730392159557125389785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1746041063385653109284352459345859, 1)], hprime := hprime_8313, heq := rfl },
  { C := 3380195, D := 1824768, P := 1919600818027, Q := 1777932199680, lo := 2615117, hi := 5230230, k := 2481200573215, N0 := 42102271620404056359385268034278773985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1879, 1), (2260331, 1), (24180791908258853361383, 1)], hprime := hprime_8314, heq := rfl },
  { C := 3380195, D := 1824768, P := 1800604943381, Q := 1667717775360, lo := 26186552, hi := 52373102, k := 232424493665, N0 := 37044215572580809667040668812881669535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (15731, 1), (3367276718542123509850560691, 1)], hprime := hprime_8315, heq := rfl },
  { C := 3380195, D := 1824768, P := 1919380862621, Q := 1777728476160, lo := 2619205, hi := 5238407, k := 2477043870665, N0 := 42092623660562331230265150524523156535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1367, 1), (42719, 1), (2690047, 1), (55368791, 1), (10562108591, 1)], hprime := hprime_8316, heq := rfl },
  { C := 3380195, D := 1824768, P := 1919300878837, Q := 1777654394880, lo := 2620695, hi := 5241387, k := 2475532342465, N0 := 42089115585636590416457411131183868735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1699, 1), (7717153, 1), (1413843077, 1), (94152278541931, 1)], hprime := hprime_8317, heq := rfl },
  { C := 3380195, D := 1824768, P := 1919140911269, Q := 1777506232320, lo := 2623680, hi := 5247358, k := 2472509286065, N0 := 42082099874357290834601254048111155535, pe := [(5, 1), (7, 2), (13, 1), (43, 1), (53, 2), (109387518751419613262936794853, 1)], hprime := hprime_8318, heq := rfl },
  { C := 3380195, D := 1824768, P := 132429806291, Q := 122656343040, lo := 2625802, hi := 5251600, k := 170477022695, N0 := 200380364836326306204073944909550105, pe := [(5, 1), (7, 1), (23, 1), (49485467365259, 1), (5030157763973459279, 1)], hprime := hprime_8319, heq := rfl },
  { C := 3380195, D := 1824768, P := 1918900959917, Q := 1777283988480, lo := 2628172, hi := 5256342, k := 2467974701465, N0 := 42071577403868796576215322682516741735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (7039133, 1), (8546422530832073809795477, 1)], hprime := hprime_8320, heq := rfl },
  { C := 3380195, D := 1824768, P := 1918720996403, Q := 1777117305600, lo := 2631552, hi := 5263102, k := 2464573763015, N0 := 42063686414441409285014538762294972985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1933, 1), (10132491727, 1), (12722542577919079447, 1)], hprime := hprime_8321, heq := rfl },
  { C := 3380195, D := 1824768, P := 1918641012619, Q := 1777043224320, lo := 2633057, hi := 5266112, k := 2463062234815, N0 := 42060179545589169097044934053871806785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (281, 2), (2567551411, 1), (8603042488774711529, 1)], hprime := hprime_8322, heq := rfl },
  { C := 3380195, D := 1824768, P := 1918601020727, Q := 1777006183680, lo := 2633811, hi := 5267619, k := 2462306470715, N0 := 42058426165984571758780046912610956485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (26031005762799874827880118531917, 1)], hprime := hprime_8323, heq := rfl },
  { C := 3380195, D := 1824768, P := 1918221097753, Q := 1776654297600, lo := 2640990, hi := 5281977, k := 2455126711765, N0 := 42041770882556528672950799901244744235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (2806543, 1), (6560933923, 1), (1552124432567441, 1)], hprime := hprime_8324, heq := rfl },
  { C := 3380195, D := 1824768, P := 1917981146401, Q := 1776432053760, lo := 2645546, hi := 5291089, k := 2450592127165, N0 := 42031253455648127940797068127117748035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6871, 1), (651997, 1), (389062640087648017203107, 1)], hprime := hprime_8325, heq := rfl },
  { C := 3380195, D := 1824768, P := 1917941154509, Q := 1776395013120, lo := 2646307, hi := 5292611, k := 2449836363065, N0 := 42029500679080280915451248328314958535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (67, 1), (5392202691479, 1), (155619587166243623, 1)], hprime := hprime_8326, heq := rfl },
  { C := 3380195, D := 1824768, P := 1917921158563, Q := 1776376492800, lo := 2646688, hi := 5293372, k := 2449458481015, N0 := 42028624304501738091708317232151246985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (229, 1), (128351, 1), (452638899108521543595011, 1)], hprime := hprime_8327, heq := rfl },
  { C := 3380195, D := 1824768, P := 1917881166671, Q := 1776339452160, lo := 2647449, hi := 5294895, k := 2448702716915, N0 := 42026871582755413822082412646299190285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (74219861, 1), (3354452295502371349929317, 1)], hprime := hprime_8328, heq := rfl },
  { C := 3380195, D := 1824768, P := 1917641215319, Q := 1776117208320, lo := 2652029, hi := 5304055, k := 2444168132315, N0 := 42016356019778786784405798112497109285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4547, 1), (971153, 1), (394564954026984919536349, 1)], hprime := hprime_8329, heq := rfl },
  { C := 3380195, D := 1824768, P := 1917621219373, Q := 1776098688000, lo := 2652411, hi := 5304820, k := 2443790250265, N0 := 42015479782254050849962655048710229735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (219943, 1), (381169, 1), (687007, 1), (495910548776921, 1)], hprime := hprime_8330, heq := rfl },
  { C := 3380195, D := 1824768, P := 1917521239643, Q := 1776006086400, lo := 2654325, hi := 5308648, k := 2441900840015, N0 := 42011098731684178067046727762152663985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10159, 1), (171484871903861825533204008421, 1)], hprime := hprime_8331, heq := rfl },
  { C := 3380195, D := 1824768, P := 1917441255859, Q := 1775932005120, lo := 2655859, hi := 5311714, k := 2440389311815, N0 := 42007594055692848107873731571758809785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5189, 1), (11093, 1), (56910710159, 1), (531757781069413, 1)], hprime := hprime_8332, heq := rfl },
  { C := 3380195, D := 1824768, P := 1917341276129, Q := 1775839403520, lo := 2657778, hi := 5315553, k := 2438499901565, N0 := 42003213416284395992857168382331740035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (161983147, 1), (10216543327, 1), (1052498383314061, 1)], hprime := hprime_8333, heq := rfl },
  { C := 3380195, D := 1824768, P := 1800404983921, Q := 1667532572160, lo := 26616381, hi := 53232758, k := 228645673165, N0 := 37035988392449353038281504606541834035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (16433, 1), (917783, 1), (4078717, 1), (24966417903743843, 1)], hprime := hprime_8334, heq := rfl },
  { C := 3380195, D := 1824768, P := 1917101324777, Q := 1775617159680, lo := 2662396, hi := 5324789, k := 2433965316965, N0 := 41992700813669997764055975347869230235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (91650099443827270129000240836931, 1)], hprime := hprime_8335, heq := rfl },
  { C := 3380195, D := 1824768, P := 1917081328831, Q := 1775598639360, lo := 2662782, hi := 5325561, k := 2433587434915, N0 := 41991824822842114230352450742360648285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (81983441, 1), (1914857591, 1), (19914053212477, 1)], hprime := hprime_8336, heq := rfl },
  { C := 3380195, D := 1824768, P := 1789507193351, Q := 1657438997760, lo := 266471148, hi := 532942292, k := 22699955915, N0 := 36588988920292928136019891800429439285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (3413, 1), (19328538559529796158298941341, 1)], hprime := hprime_8337, heq := rfl },
  { C := 3380195, D := 1824768, P := 1916781389641, Q := 1775320834560, lo := 2668581, hi := 5337159, k := 2427919204165, N0 := 41978686056854316339197885918746575035, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (89, 1), (227, 1), (839, 1), (328331, 1), (602267, 1), (1079977, 1), (11729093, 1)], hprime := hprime_8338, heq := rfl },
  { C := 3380195, D := 1824768, P := 1800364992029, Q := 1667495531520, lo := 26704057, hi := 53408111, k := 227889909065, N0 := 37034343066066107223969502191175332535, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (1710305436975991, 1), (21900793284307139, 1)], hprime := hprime_8339, heq := rfl },
  { C := 3380195, D := 1824768, P := 188307071933, Q := 174409804800, lo := 2670416, hi := 5340829, k := 238358005865, N0 := 405151017027186449975432160932362135, pe := [(5, 1), (7, 1), (47, 1), (173, 1), (69427, 1), (429520347973, 1), (47741140063361, 1)], hprime := hprime_8340, heq := rfl },
  { C := 3380195, D := 1824768, P := 1916681409911, Q := 1775228232960, lo := 2670520, hi := 5341037, k := 2426029793915, N0 := 41974306925037740006478991085464657285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1740589132284376529399916694400359, 1)], hprime := hprime_8341, heq := rfl },
  { C := 3380195, D := 1824768, P := 1916601426127, Q := 1775154151680, lo := 2672073, hi := 5344143, k := 2424518265715, N0 := 41970803784049047207463620857691321485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (11969, 1), (413159, 1), (5253033046625980373027, 1)], hprime := hprime_8342, heq := rfl },
  { C := 3380195, D := 1824768, P := 1916541438289, Q := 1775098590720, lo := 2673239, hi := 5346476, k := 2423384619565, N0 := 41968176524245192430711944809525102035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (41632331803, 1), (2458969693622137910659, 1)], hprime := hprime_8343, heq := rfl },
  { C := 3380195, D := 1824768, P := 1916501446397, Q := 1775061550080, lo := 2674018, hi := 5348032, k := 2422628855465, N0 := 41966425063393891542644090121539899735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (197, 1), (4033753, 1), (144779301409, 1), (1163561525237, 1)], hprime := hprime_8344, heq := rfl },
  { C := 3380195, D := 1824768, P := 1800344996083, Q := 1667477011200, lo := 26748113, hi := 53496224, k := 227512027015, N0 := 37033520416579865005743479786729764985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1535704765356826249460646062066339, 1)], hprime := hprime_8345, heq := rfl },
  { C := 3380195, D := 1824768, P := 1916381470721, Q := 1774950428160, lo := 2676355, hi := 5352707, k := 2420361563165, N0 := 41961170900126079901320186909387224035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (439, 1), (3963654688041033440402568643831, 1)], hprime := hprime_8346, heq := rfl },
  { C := 3380195, D := 1824768, P := 1916321482883, Q := 1774894867200, lo := 2677525, hi := 5355048, k := 2419227917015, N0 := 41958543941840600281028044532450034985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1739935473433157797264277193964339, 1)], hprime := hprime_8347, heq := rfl },
  { C := 3380195, D := 1824768, P := 1916301486937, Q := 1774876346880, lo := 2677916, hi := 5355828, k := 2418850034965, N0 := 41957668307352614659503968811121216235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (370949, 1), (28086227109903318376218083, 1)], hprime := hprime_8348, heq := rfl },
  { C := 3380195, D := 1824768, P := 1916181511261, Q := 1774765224960, lo := 2680260, hi := 5360518, k := 2416582742665, N0 := 41952414692300030575379217728475868535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (109, 1), (337, 1), (1871, 1), (36534117163, 1), (22350086039971, 1)], hprime := hprime_8349, heq := rfl },
  { C := 3380195, D := 1824768, P := 1915881572071, Q := 1774487420160, lo := 2686141, hi := 5372280, k := 2410914511915, N0 := 41939282093733542702715114361819235285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (499, 1), (1933, 1), (11489, 1), (8942808671, 1), (17548708397183, 1)], hprime := hprime_8350, heq := rfl },
  { C := 3380195, D := 1824768, P := 1915821584233, Q := 1774431859200, lo := 2687321, hi := 5374639, k := 2409780865765, N0 := 41936655820717097528921912146766206235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (419, 1), (36583, 1), (1006309, 1), (367234485017712139, 1)], hprime := hprime_8351, heq := rfl },
  { C := 3380195, D := 1824768, P := 1915601628827, Q := 1774228135680, lo := 2691655, hi := 5383307, k := 2405624163215, N0 := 41927026856533007256752415924439503985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (1361, 1), (395407, 1), (9586816636144674687461, 1)], hprime := hprime_8352, heq := rfl },
  { C := 3380195, D := 1824768, P := 1915401669367, Q := 1774042932480, lo := 2695609, hi := 5391214, k := 2401845342715, N0 := 41918274212105937052605935585325780485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2879, 1), (36151, 1), (16701448858487135107377391, 1)], hprime := hprime_8353, heq := rfl },
  { C := 3380195, D := 1824768, P := 1915241701799, Q := 1773894769920, lo := 2698780, hi := 5397557, k := 2398822286315, N0 := 41911272754422553957927733869443595285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (175519, 1), (9901920780318387446093297161, 1)], hprime := hprime_8354, heq := rfl },
  { C := 3380195, D := 1824768, P := 1915221705853, Q := 1773876249600, lo := 2699177, hi := 5398351, k := 2398444404265, N0 := 41910397613328273137882895064671371735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (101348373571, 1), (2449738295013604083737, 1)], hprime := hprime_8355, heq := rfl },
  { C := 3380195, D := 1824768, P := 1915121726123, Q := 1773783648000, lo := 2701164, hi := 5402325, k := 2396554994015, N0 := 41906022044910675926958489073187085985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1737757497197208207628384369611739, 1)], hprime := hprime_8356, heq := rfl },
  { C := 3380195, D := 1824768, P := 1914981754501, Q := 1773654005760, lo := 2703951, hi := 5407899, k := 2393909819665, N0 := 41899896632876699121703727175764215535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3297417917, 1), (526928503621420131737977, 1)], hprime := hprime_8357, heq := rfl },
  { C := 3380195, D := 1824768, P := 1914941762609, Q := 1773616965120, lo := 2704749, hi := 5409494, k := 2393154055565, N0 := 41898146597384989882353668024498066035, pe := [(5, 1), (7, 2), (13, 2), (31, 1), (53, 1), (14233438031, 1), (43270772110463721059, 1)], hprime := hprime_8358, heq := rfl },
  { C := 3380195, D := 1824768, P := 1914921766663, Q := 1773598444800, lo := 2705148, hi := 5410292, k := 2392776173515, N0 := 41897271593344515951608617252102674485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (3926707, 1), (4135101759790194124797511, 1)], hprime := hprime_8359, heq := rfl },
  { C := 3380195, D := 1824768, P := 1914801790987, Q := 1773487322880, lo := 2707544, hi := 5415084, k := 2390508881215, N0 := 41892021760977002012158015863057889985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (832771, 1), (9482929, 1), (31425190721327162303, 1)], hprime := hprime_8360, heq := rfl },
  { C := 3380195, D := 1824768, P := 1914701811257, Q := 1773394721280, lo := 2709544, hi := 5419085, k := 2388619470965, N0 := 41887647151936053026332126098211428235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (891935987429, 1), (1947444157699063598741, 1)], hprime := hprime_8361, heq := rfl },
  { C := 3380195, D := 1824768, P := 1914681815311, Q := 1773376200960, lo := 2709944, hi := 5419885, k := 2388241588915, N0 := 41886772257538624607026905751717502285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (277, 1), (10303, 1), (46816916674122292175538353, 1)], hprime := hprime_8362, heq := rfl },
  { C := 3380195, D := 1824768, P := 1914581835581, Q := 1773283599360, lo := 2711948, hi := 5423893, k := 2386352178665, N0 := 41882397922605289399800592051624704535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (25922057505921742768513182822127, 1)], hprime := hprime_8363, heq := rfl },
  { C := 3380195, D := 1824768, P := 1914521847743, Q := 1773228038400, lo := 2713152, hi := 5426301, k := 2385218532515, N0 := 41879773431288333786904634257470491485, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (16267, 1), (1390979, 1), (378088074529563318541, 1)], hprime := hprime_8364, heq := rfl },
  { C := 3380195, D := 1824768, P := 1800165032569, Q := 1667310328320, lo := 27151308, hi := 54302613, k := 224111088565, N0 := 37026116982365105709608642243850153035, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (14797, 1), (1439903, 1), (332088822638362240747, 1)], hprime := hprime_8365, heq := rfl },
  { C := 3380195, D := 1824768, P := 1914341884229, Q := 1773061355520, lo := 2716771, hi := 5433539, k := 2381817594065, N0 := 41871900450731171749695997791564447535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11083, 1), (156667196976453494206302542623, 1)], hprime := hprime_8366, heq := rfl },
  { C := 3380195, D := 1824768, P := 1914281896391, Q := 1773005794560, lo := 2717979, hi := 5435956, k := 2380683947915, N0 := 41869276288343352671119531275114631285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (390036539, 1), (4451464290665770956409781, 1)], hprime := hprime_8367, heq := rfl },
  { C := 3380195, D := 1824768, P := 1914221908553, Q := 1772950233600, lo := 2719189, hi := 5438375, k := 2379550301765, N0 := 41866652208187817726122937578090914235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2908282942289, 1), (19256733430308022871, 1)], hprime := hprime_8368, heq := rfl },
  { C := 3380195, D := 1824768, P := 1914201912607, Q := 1772931713280, lo := 2719592, hi := 5439182, k := 2379172419715, N0 := 41865777533076480329697378083399919485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1264259119, 1), (398311703123, 1), (3447567145147, 1)], hprime := hprime_8369, heq := rfl },
  { C := 3380195, D := 1824768, P := 1914141924769, Q := 1772876152320, lo := 2720804, hi := 5441604, k := 2378038773565, N0 := 41863153562563990896140614812277668035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (123217, 1), (612556577783396017399795399, 1)], hprime := hprime_8370, heq := rfl },
  { C := 3380195, D := 1824768, P := 1914101932877, Q := 1772839111680, lo := 2721612, hi := 5443220, k := 2377283009465, N0 := 41861404294573600236869368642321777735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (26251, 1), (9446754626182406020092757777, 1)], hprime := hprime_8371, heq := rfl },
  { C := 3380195, D := 1824768, P := 1914081936931, Q := 1772820591360, lo := 2722016, hi := 5444029, k := 2376905127415, N0 := 41860529674283785596163724360581515785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (661, 1), (2322917, 1), (1130530546287648856974907, 1)], hprime := hprime_8372, heq := rfl },
  { C := 3380195, D := 1824768, P := 1914021949093, Q := 1772765030400, lo := 2723230, hi := 5446456, k := 2375771481265, N0 := 41857905868235864429766706728311462735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (4973530708363858758178986759161, 1)], hprime := hprime_8373, heq := rfl },
  { C := 3380195, D := 1824768, P := 1913742005849, Q := 1772505745920, lo := 2728908, hi := 5457813, k := 2370481132565, N0 := 41845662527305766975025609501240749035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (38639, 1), (8043487, 1), (5583325401549482781113, 1)], hprime := hprime_8374, heq := rfl },
  { C := 3380195, D := 1824768, P := 1800065052839, Q := 1667217726720, lo := 27380638, hi := 54761272, k := 222221678315, N0 := 37022004283149122175677682351129643285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (842407, 1), (57090931, 1), (321013757, 1), (99439727111, 1)], hprime := hprime_8375, heq := rfl },
  { C := 3380195, D := 1824768, P := 1913142127469, Q := 1771950136320, lo := 2741162, hi := 5482320, k := 2359144671065, N0 := 41819432827108775558342503153526970535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (207287, 1), (35836453, 1), (13732350094334539807, 1)], hprime := hprime_8376, heq := rfl },
  { C := 3380195, D := 1824768, P := 1913022151793, Q := 1771839014400, lo := 2743627, hi := 5487250, k := 2356877378765, N0 := 41814187873856786877964355717097405235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (841019, 1), (28939422623, 1), (253532950493237, 1)], hprime := hprime_8377, heq := rfl },
  { C := 3380195, D := 1824768, P := 1913002155847, Q := 1771820494080, lo := 2744038, hi := 5488073, k := 2356499496715, N0 := 41813313746960677038737948351913738485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3573316973, 1), (193696524611, 1), (2505151240913, 1)], hprime := hprime_8378, heq := rfl },
  { C := 3380195, D := 1824768, P := 1912602236927, Q := 1771450087680, lo := 2752291, hi := 5504579, k := 2348941855715, N0 := 41795833127791776704406833501516051485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (133322168225304316510332967037803, 1)], hprime := hprime_8379, heq := rfl },
  { C := 3380195, D := 1824768, P := 1912582240981, Q := 1771431567360, lo := 2752705, hi := 5505408, k := 2348563973665, N0 := 41794959192770996510200129381659949535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (1283, 1), (20162072877482014563292502269, 1)], hprime := hprime_8380, heq := rfl },
  { C := 3380195, D := 1824768, P := 1912422273413, Q := 1771283404800, lo := 2756023, hi := 5512042, k := 2345540917265, N0 := 41787968041533891490865987700515530735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2029, 1), (55219, 1), (503266219, 1), (4390334224227583, 1)], hprime := hprime_8381, heq := rfl },
  { C := 3380195, D := 1824768, P := 1912122334223, Q := 1771005600000, lo := 2762266, hi := 5524528, k := 2339872686515, N0 := 41774861209083098806562034420703313485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (281, 1), (5212250758553, 1), (1140557991785579, 1)], hprime := hprime_8382, heq := rfl },
  { C := 3380195, D := 1824768, P := 1912102338277, Q := 1770987079680, lo := 2762683, hi := 5525363, k := 2339494804465, N0 := 41773987493348409635234991152650142735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (4134325281390672244741658149831, 1)], hprime := hprime_8383, heq := rfl },
  { C := 3380195, D := 1824768, P := 1911982362601, Q := 1770875957760, lo := 2765189, hi := 5530376, k := 2337227512165, N0 := 41768745390815604252292434789658683035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (118649820611507, 1), (14598125008923373987, 1)], hprime := hprime_8384, heq := rfl },
  { C := 3380195, D := 1824768, P := 1911922374763, Q := 1770820396800, lo := 2766444, hi := 5532886, k := 2336093866015, N0 := 41766124462897627761190965837302101985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (521, 1), (701, 1), (80714221963, 1), (58753143254715293, 1)], hprime := hprime_8385, heq := rfl },
  { C := 3380195, D := 1824768, P := 1911882382871, Q := 1770783356160, lo := 2767282, hi := 5534561, k := 2335338101915, N0 := 41764377223303579063556582546523325285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (407698169, 1), (4247955733525155185517311, 1)], hprime := hprime_8386, heq := rfl },
  { C := 3380195, D := 1824768, P := 1911502459897, Q := 1770431470080, lo := 2775264, hi := 5550525, k := 2328158342965, N0 := 41747780269975748063717122114736812235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (99473963, 1), (17403504197927829050018203, 1)], hprime := hprime_8387, heq := rfl },
  { C := 3380195, D := 1824768, P := 1911342492329, Q := 1770283307520, lo := 2778640, hi := 5557277, k := 2325135286565, N0 := 41740793065888281456216875766045155035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1730905787513509494348616038401209, 1)], hprime := hprime_8388, heq := rfl },
  { C := 3380195, D := 1824768, P := 1911222516653, Q := 1770172185600, lo := 2781178, hi := 5562352, k := 2322867994265, N0 := 41735553046573340790631097495181541735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1990295762608253, 1), (28050434595721823, 1)], hprime := hprime_8389, heq := rfl },
  { C := 3380195, D := 1824768, P := 1911042553139, Q := 1770005502720, lo := 2784993, hi := 5569983, k := 2319467055815, N0 := 41727693634343060794101476234581865785, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (41, 1), (53, 1), (133033, 1), (229459, 1), (3679219, 1), (996762721459, 1)], hprime := hprime_8390, heq := rfl },
  { C := 3380195, D := 1824768, P := 1799865093379, Q := 1667032523520, lo := 27851198, hi := 55702393, k := 218442857815, N0 := 37013779569986189554314702727572783785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (887, 1), (2531, 1), (3792821, 1), (24457949, 1), (46943813699, 1)], hprime := hprime_8391, heq := rfl },
  { C := 3380195, D := 1824768, P := 1911022557193, Q := 1769986982400, lo := 2785418, hi := 5570833, k := 2319089173765, N0 := 41726820412002076424253669883085290235, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (35305610434571, 1), (368495900409551023, 1)], hprime := hprime_8392, heq := rfl },
  { C := 3380195, D := 1824768, P := 1910982565301, Q := 1769949941760, lo := 2786268, hi := 5572532, k := 2318333409665, N0 := 41725073994730869062418014786567505535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (15980065883039, 1), (327117132077566001, 1)], hprime := hprime_8393, heq := rfl },
  { C := 3380195, D := 1824768, P := 1910842593679, Q := 1769820299520, lo := 2789246, hi := 5578489, k := 2315688235315, N0 := 41718961822094637763522776816746606285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2659, 1), (95873, 1), (181837, 1), (1077641, 1), (34631811400961, 1)], hprime := hprime_8394, heq := rfl },
  { C := 3380195, D := 1824768, P := 1910802601787, Q := 1769783258880, lo := 2790098, hi := 5580193, k := 2314932471215, N0 := 41717215569287998668846867359081019985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (336685777, 1), (5138108571441709122467707, 1)], hprime := hprime_8395, heq := rfl },
  { C := 3380195, D := 1824768, P := 1910602642327, Q := 1769598055680, lo := 2794368, hi := 5588732, k := 2311153650715, N0 := 41708484853470030752666472200260416485, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (7970350376311286978899392828767, 1)], hprime := hprime_8396, heq := rfl },
  { C := 3380195, D := 1824768, P := 1910502662597, Q := 1769505454080, lo := 2796508, hi := 5593012, k := 2309264240465, N0 := 41704119838195564017825744701792194735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1847, 1), (4651, 1), (609907, 1), (4083631, 1), (2607393958931, 1)], hprime := hprime_8397, heq := rfl },
  { C := 3380195, D := 1824768, P := 1910322699083, Q := 1769338771200, lo := 2800368, hi := 5600734, k := 2305863302015, N0 := 41696263386327512830171544940532089985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (4670387, 1), (229122148153, 1), (230829807778007, 1)], hprime := hprime_8398, heq := rfl },
  { C := 3380195, D := 1824768, P := 1910182727461, Q := 1769209128960, lo := 2803379, hi := 5606755, k := 2303218127665, N0 := 41690153324319907626493042669314403535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (3659, 1), (1010694989, 1), (66782959977384737837, 1)], hprime := hprime_8399, heq := rfl }]
