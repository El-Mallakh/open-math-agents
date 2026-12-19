-- fac_part_34.lean (t387): gap-table entries 13600..13999 (400 entries).
-- hprime_13600.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_13600 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (70237, 1), (6568519, 1), (399658680276781228451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP70237
  · exact FacP7.primeP6568519
  · exact FacP23.primeP399658680276781228451

private theorem hprime_13601 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (13457, 1), (748057, 1), (1097119259752406410483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP13457
  · exact FacP5.primeP748057
  · exact FacP23.primeP1097119259752406410483

private theorem hprime_13602 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (4481, 1), (426407, 1), (922861, 1), (4148899, 1), (667161773, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP0.primeP4481
  · exact FacP5.primeP426407
  · exact FacP5.primeP922861
  · exact FacP7.primeP4148899
  · exact FacP11.primeP667161773

private theorem hprime_13603 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1091, 1), (24919, 1), (1379963155993, 1), (63868793628137, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1091
  · exact FacP1.primeP24919
  · exact FacP15.primeP1379963155993
  · exact FacP17.primeP63868793628137

private theorem hprime_13604 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1559, 1), (1637, 1), (3232566827143, 1), (290427920373881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1559
  · exact FacP0.primeP1637
  · exact FacP16.primeP3232566827143
  · exact FacP18.primeP290427920373881

private theorem hprime_13605 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (5128660877, 1), (27478254941299487828071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP12.primeP5128660877
  · exact FacP24.primeP27478254941299487828071

private theorem hprime_13606 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1309031226740311, 1), (261448577018875457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP1309031226740311
  · exact FacP21.primeP261448577018875457

private theorem hprime_13607 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1061, 1), (2257733101733932915335062770369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1061
  · exact FacP28.primeP2257733101733932915335062770369

private theorem hprime_13608 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (43, 1), (53, 1), (719, 1), (241229, 1), (24705553955973067451171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP719
  · exact FacP4.primeP241229
  · exact FacP24.primeP24705553955973067451171

private theorem hprime_13609 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (611069, 1), (9126083, 1), (61355497355452823701, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP611069
  · exact FacP8.primeP9126083
  · exact FacP22.primeP61355497355452823701

private theorem hprime_13610 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (69767, 1), (67240403, 1), (336632213643660937259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP69767
  · exact FacP9.primeP67240403
  · exact FacP23.primeP336632213643660937259

private theorem hprime_13611 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (31957, 1), (74940025083797887293339660277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP31957
  · exact FacP28.primeP74940025083797887293339660277

private theorem hprime_13612 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (67, 1), (116891967259, 1), (5012649692089811623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP67
  · exact FacP14.primeP116891967259
  · exact FacP22.primeP5012649692089811623

private theorem hprime_13613 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (48598339, 1), (49261952080279286904248201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP48598339
  · exact FacP26.primeP49261952080279286904248201

private theorem hprime_13614 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (51497861, 1), (9001304111, 1), (3406609684964809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP51497861
  · exact FacP13.primeP9001304111
  · exact FacP19.primeP3406609684964809

private theorem hprime_13615 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 2), (863507797, 1), (41310956237, 1), (97389641729, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP863507797
  · exact FacP13.primeP41310956237
  · exact FacP14.primeP97389641729

private theorem hprime_13616 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (20231, 1), (145451, 1), (24501643, 1), (70778209068067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP1.primeP20231
  · exact FacP3.primeP145451
  · exact FacP8.primeP24501643
  · exact FacP17.primeP70778209068067

private theorem hprime_13617 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (353, 1), (971, 1), (8353, 1), (10026372366619257947027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP0.primeP971
  · exact FacP0.primeP8353
  · exact FacP24.primeP10026372366619257947027

private theorem hprime_13618 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (3581, 1), (24547, 1), (1432665720842635305070483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP3581
  · exact FacP1.primeP24547
  · exact FacP25.primeP1432665720842635305070483

private theorem hprime_13619 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53629, 1), (4353691, 1), (1092605248715450718637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP53629
  · exact FacP7.primeP4353691
  · exact FacP23.primeP1092605248715450718637

private theorem hprime_13620 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (111253, 1), (110832431, 1), (194033291550119184073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP111253
  · exact FacP10.primeP110832431
  · exact FacP23.primeP194033291550119184073

private theorem hprime_13621 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (3848613147853, 1), (3155168233497507299, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP16.primeP3848613147853
  · exact FacP21.primeP3155168233497507299

private theorem hprime_13622 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (39607, 1), (60394566526786599836203084387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP39607
  · exact FacP28.primeP60394566526786599836203084387

private theorem hprime_13623 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (35699661176928518260873714999967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP29.primeP35699661176928518260873714999967

private theorem hprime_13624 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (167, 1), (28619, 1), (3980516628967999352932451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP167
  · exact FacP2.primeP28619
  · exact FacP25.primeP3980516628967999352932451

private theorem hprime_13625 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2391621863862556726616700996714209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2391621863862556726616700996714209

private theorem hprime_13626 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (929, 1), (27045253252327, 1), (475427837370647033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP929
  · exact FacP17.primeP27045253252327
  · exact FacP21.primeP475427837370647033

private theorem hprime_13627 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (103978006586162524850255466443893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP103978006586162524850255466443893

private theorem hprime_13628 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (11779501167241957872780357450613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP11779501167241957872780357450613

private theorem hprime_13629 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (337, 1), (545742571435540364675974181539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP28.primeP545742571435540364675974181539

private theorem hprime_13630 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (4813, 1), (375331057, 1), (7924850095243635947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP4813
  · exact FacP10.primeP375331057
  · exact FacP22.primeP7924850095243635947

private theorem hprime_13631 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (95419, 1), (148893541843, 1), (476674078136689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP3.primeP95419
  · exact FacP14.primeP148893541843
  · exact FacP18.primeP476674078136689

private theorem hprime_13632 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (67, 1), (151, 1), (367, 1), (503, 1), (17253533008186583160323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP151
  · exact FacP0.primeP367
  · exact FacP0.primeP503
  · exact FacP24.primeP17253533008186583160323

private theorem hprime_13633 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (10009, 1), (153247, 1), (53963027, 1), (671460304049803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP1.primeP10009
  · exact FacP3.primeP153247
  · exact FacP9.primeP53963027
  · exact FacP18.primeP671460304049803

private theorem hprime_13634 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (1223, 1), (2857, 1), (4014706951, 1), (3476687672207201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1223
  · exact FacP0.primeP2857
  · exact FacP12.primeP4014706951
  · exact FacP19.primeP3476687672207201

private theorem hprime_13635 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (777431, 1), (1822477, 1), (1686483094720973900807, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP777431
  · exact FacP6.primeP1822477
  · exact FacP23.primeP1686483094720973900807

private theorem hprime_13636 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (4273, 1), (3561641105728345839119045899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP4273
  · exact FacP27.primeP3561641105728345839119045899

private theorem hprime_13637 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4793, 1), (277868321, 1), (383149813, 1), (4682056812131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4793
  · exact FacP10.primeP277868321
  · exact FacP10.primeP383149813
  · exact FacP16.primeP4682056812131

private theorem hprime_13638 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (151, 1), (190612033828016679338744621983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP151
  · exact FacP28.primeP190612033828016679338744621983

private theorem hprime_13639 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 2), (53, 1), (743, 1), (85607107891, 1), (3006031764809071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP743
  · exact FacP14.primeP85607107891
  · exact FacP19.primeP3006031764809071

private theorem hprime_13640 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (839, 1), (2963, 1), (236111, 1), (3392753279, 1), (38689797943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP839
  · exact FacP0.primeP2963
  · exact FacP4.primeP236111
  · exact FacP12.primeP3392753279
  · exact FacP13.primeP38689797943

private theorem hprime_13641 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (18341, 1), (186871, 1), (696838503736755511488869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP18341
  · exact FacP4.primeP186871
  · exact FacP25.primeP696838503736755511488869

private theorem hprime_13642 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (359, 1), (911, 1), (1559, 1), (2297, 1), (6818152011513206183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP0.primeP911
  · exact FacP0.primeP1559
  · exact FacP0.primeP2297
  · exact FacP22.primeP6818152011513206183

private theorem hprime_13643 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (36715834610596469912380778065373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP29.primeP36715834610596469912380778065373

private theorem hprime_13644 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3739005463729771, 1), (638480360375418479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP3739005463729771
  · exact FacP21.primeP638480360375418479

private theorem hprime_13645 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (53, 1), (4337, 1), (52036903, 1), (62584912293409899271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4337
  · exact FacP9.primeP52036903
  · exact FacP22.primeP62584912293409899271

private theorem hprime_13646 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (190611708958487, 1), (27888336457237153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP18.primeP190611708958487
  · exact FacP20.primeP27888336457237153

private theorem hprime_13647 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (27864103, 1), (355374914661077897175883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP8.primeP27864103
  · exact FacP25.primeP355374914661077897175883

private theorem hprime_13648 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (1033, 1), (20123, 1), (208344007291215588472051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP1033
  · exact FacP1.primeP20123
  · exact FacP25.primeP208344007291215588472051

private theorem hprime_13649 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (67, 1), (22917794833519, 1), (5162835854923993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP17.primeP22917794833519
  · exact FacP19.primeP5162835854923993

private theorem hprime_13650 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (2633, 1), (1229731, 1), (56682849304848663853211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2633
  · exact FacP6.primeP1229731
  · exact FacP24.primeP56682849304848663853211

private theorem hprime_13651 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3843155293, 1), (620790199998116182530163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP3843155293
  · exact FacP25.primeP620790199998116182530163

private theorem hprime_13652 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (331, 1), (379312373361350850374867182001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP28.primeP379312373361350850374867182001

private theorem hprime_13653 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (113, 1), (2029, 1), (5981, 1), (137633, 1), (972198980532076183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP2029
  · exact FacP0.primeP5981
  · exact FacP3.primeP137633
  · exact FacP21.primeP972198980532076183

private theorem hprime_13654 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (167, 2), (191, 1), (5209, 1), (4014780689, 1), (1259327875283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP191
  · exact FacP0.primeP5209
  · exact FacP12.primeP4014780689
  · exact FacP15.primeP1259327875283

private theorem hprime_13655 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (782993, 1), (7098924213923, 1), (9176839192999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP782993
  · exact FacP16.primeP7098924213923
  · exact FacP16.primeP9176839192999

private theorem hprime_13656 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (149, 1), (1553, 1), (14387, 1), (102305062338587360839183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP1553
  · exact FacP1.primeP14387
  · exact FacP24.primeP102305062338587360839183

private theorem hprime_13657 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2384007660074556586929366357855139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2384007660074556586929366357855139

private theorem hprime_13658 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (129419, 1), (635156339018280287529240389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP3.primeP129419
  · exact FacP27.primeP635156339018280287529240389

private theorem hprime_13659 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (35572054506282292848651282995777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP29.primeP35572054506282292848651282995777

private theorem hprime_13660 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107209, 1), (328829, 1), (67599529657686681318269, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP107209
  · exact FacP4.primeP328829
  · exact FacP24.primeP67599529657686681318269

private theorem hprime_13661 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (39243313457, 1), (91134094451, 1), (666296453027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP39243313457
  · exact FacP14.primeP91134094451
  · exact FacP15.primeP666296453027

private theorem hprime_13662 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (419, 1), (599, 1), (2003, 1), (8501, 1), (5115316505058281957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP419
  · exact FacP0.primeP599
  · exact FacP0.primeP2003
  · exact FacP0.primeP8501
  · exact FacP22.primeP5115316505058281957

private theorem hprime_13663 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (113, 1), (95093, 1), (13043658377780798405407163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP3.primeP95093
  · exact FacP26.primeP13043658377780798405407163

private theorem hprime_13664 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (719, 1), (15887, 1), (2343600362815244787960967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP719
  · exact FacP1.primeP15887
  · exact FacP25.primeP2343600362815244787960967

private theorem hprime_13665 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (105683, 1), (3417523, 1), (507331081689996668827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP105683
  · exact FacP7.primeP3417523
  · exact FacP23.primeP507331081689996668827

private theorem hprime_13666 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67, 1), (579529, 1), (5270702587, 1), (401339290542901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP5.primeP579529
  · exact FacP12.primeP5270702587
  · exact FacP18.primeP401339290542901

private theorem hprime_13667 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (947, 1), (32713, 1), (778201, 1), (304237631, 1), (2016919139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP947
  · exact FacP2.primeP32713
  · exact FacP5.primeP778201
  · exact FacP10.primeP304237631
  · exact FacP12.primeP2016919139

private theorem hprime_13668 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2671, 1), (233969, 1), (2525829418144316241964411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2671
  · exact FacP4.primeP233969
  · exact FacP25.primeP2525829418144316241964411

private theorem hprime_13669 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (32027, 1), (58802351623, 1), (66554648600936861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP2.primeP32027
  · exact FacP14.primeP58802351623
  · exact FacP20.primeP66554648600936861

private theorem hprime_13670 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (24419, 1), (97519582657582308760258150511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP24419
  · exact FacP28.primeP97519582657582308760258150511

private theorem hprime_13671 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2381075817711434692214120997047089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2381075817711434692214120997047089

private theorem hprime_13672 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (133657, 1), (5170163, 1), (492189962915893379897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP133657
  · exact FacP7.primeP5170163
  · exact FacP23.primeP492189962915893379897

private theorem hprime_13673 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (125297424351709600167403960057631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP125297424351709600167403960057631

private theorem hprime_13674 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (113, 1), (482387641, 1), (82869556888846383199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP11.primeP482387641
  · exact FacP22.primeP82869556888846383199

private theorem hprime_13675 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 2), (1081979, 1), (1431232074953872173043183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP6.primeP1081979
  · exact FacP25.primeP1431232074953872173043183

private theorem hprime_13676 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (260209, 1), (3645749, 1), (75671671, 1), (33154089738349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP260209
  · exact FacP7.primeP3645749
  · exact FacP9.primeP75671671
  · exact FacP17.primeP33154089738349

private theorem hprime_13677 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (5953, 1), (942101, 1), (169570908391, 1), (357459654169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5953
  · exact FacP5.primeP942101
  · exact FacP14.primeP169570908391
  · exact FacP15.primeP357459654169

private theorem hprime_13678 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (991, 1), (3793, 1), (403272783371926935277424893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP991
  · exact FacP0.primeP3793
  · exact FacP27.primeP403272783371926935277424893

private theorem hprime_13679 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6947, 1), (103149919, 1), (3320688014462365866173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6947
  · exact FacP9.primeP103149919
  · exact FacP24.primeP3320688014462365866173

private theorem hprime_13680 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (366697, 1), (106362201770311196229612067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP4.primeP366697
  · exact FacP26.primeP106362201770311196229612067

private theorem hprime_13681 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (311, 1), (38333, 1), (11739095631606486742006159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP2.primeP38333
  · exact FacP26.primeP11739095631606486742006159

private theorem hprime_13682 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 2), (53, 1), (89, 1), (38151539, 1), (1324332420634820476351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP9.primeP38151539
  · exact FacP23.primeP1324332420634820476351

private theorem hprime_13683 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (70957259, 1), (33520571247995660774724971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP70957259
  · exact FacP26.primeP33520571247995660774724971

private theorem hprime_13684 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (631, 1), (295541, 1), (18780211, 1), (12810572032724623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP631
  · exact FacP4.primeP295541
  · exact FacP8.primeP18780211
  · exact FacP19.primeP12810572032724623

private theorem hprime_13685 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (81221573, 1), (9752518661, 1), (7030207498019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP9.primeP81221573
  · exact FacP13.primeP9752518661
  · exact FacP16.primeP7030207498019

private theorem hprime_13686 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (347, 1), (7453640193217, 1), (7351960022129417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP347
  · exact FacP16.primeP7453640193217
  · exact FacP19.primeP7351960022129417

private theorem hprime_13687 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (479, 1), (14797, 1), (5934967979, 1), (431458295106607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP479
  · exact FacP1.primeP14797
  · exact FacP12.primeP5934967979
  · exact FacP18.primeP431458295106607

private theorem hprime_13688 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2377381718049953193780831812229259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2377381718049953193780831812229259

private theorem hprime_13689 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (53, 1), (383, 1), (397, 1), (45581882434089102902556473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP0.primeP397
  · exact FacP26.primeP45581882434089102902556473

private theorem hprime_13690 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (35419, 1), (14211319, 1), (363270896432465642813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP35419
  · exact FacP8.primeP14211319
  · exact FacP23.primeP363270896432465642813

private theorem hprime_13691 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (19974431030713209427993288679761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP19974431030713209427993288679761

private theorem hprime_13692 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (455433163, 1), (8859707739853509963577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP11.primeP455433163
  · exact FacP24.primeP8859707739853509963577

private theorem hprime_13693 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (3209, 1), (5849, 1), (2735667482417, 1), (6611501860541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3209
  · exact FacP0.primeP5849
  · exact FacP16.primeP2735667482417
  · exact FacP16.primeP6611501860541

private theorem hprime_13694 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (118387, 1), (2324911539833, 1), (8631495037169759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP118387
  · exact FacP16.primeP2324911539833
  · exact FacP19.primeP8631495037169759

private theorem hprime_13695 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (1681661, 1), (9797538937, 1), (408453901215979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP6.primeP1681661
  · exact FacP13.primeP9797538937
  · exact FacP18.primeP408453901215979

private theorem hprime_13696 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (12435027597053657289848542763729, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP29.primeP12435027597053657289848542763729

private theorem hprime_13697 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (239539, 1), (29263765747, 1), (3107973875279137, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP4.primeP239539
  · exact FacP13.primeP29263765747
  · exact FacP19.primeP3107973875279137

private theorem hprime_13698 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (21598987, 1), (2339233543, 1), (528087114656911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP8.primeP21598987
  · exact FacP12.primeP2339233543
  · exact FacP18.primeP528087114656911

private theorem hprime_13699 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (691, 1), (52313, 1), (34799783, 1), (51984683, 1), (2792913689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP691
  · exact FacP2.primeP52313
  · exact FacP9.primeP34799783
  · exact FacP9.primeP51984683
  · exact FacP12.primeP2792913689

private theorem hprime_13700 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (919, 1), (1613, 1), (7716229, 1), (71322959, 1), (148797055529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP919
  · exact FacP0.primeP1613
  · exact FacP7.primeP7716229
  · exact FacP9.primeP71322959
  · exact FacP14.primeP148797055529

private theorem hprime_13701 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (702851, 1), (4374551, 1), (16148992081, 1), (47795696569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP702851
  · exact FacP7.primeP4374551
  · exact FacP13.primeP16148992081
  · exact FacP14.primeP47795696569

private theorem hprime_13702 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (487, 1), (6971, 1), (17443, 1), (40073978556874466562569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP487
  · exact FacP0.primeP6971
  · exact FacP1.primeP17443
  · exact FacP24.primeP40073978556874466562569

private theorem hprime_13703 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (341017, 1), (69183050659, 1), (100582907971998863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP341017
  · exact FacP14.primeP69183050659
  · exact FacP20.primeP100582907971998863

private theorem hprime_13704 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (327398567, 1), (36266186081, 1), (8689162274129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP10.primeP327398567
  · exact FacP13.primeP36266186081
  · exact FacP16.primeP8689162274129

private theorem hprime_13705 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (338971418409478008411649660161877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP338971418409478008411649660161877

private theorem hprime_13706 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1142483, 1), (71615266939364762826893327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP6.primeP1142483
  · exact FacP26.primeP71615266939364762826893327

private theorem hprime_13707 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (12035172263, 1), (40248642503, 1), (288122786443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP13.primeP12035172263
  · exact FacP13.primeP40248642503
  · exact FacP15.primeP288122786443

private theorem hprime_13708 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (2131, 1), (5906601401, 1), (1438383396429825449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP2131
  · exact FacP12.primeP5906601401
  · exact FacP21.primeP1438383396429825449

private theorem hprime_13709 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 2), (1532579, 1), (62771065382412459696209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP6.primeP1532579
  · exact FacP24.primeP62771065382412459696209

private theorem hprime_13710 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (5199578714177, 1), (5124078182012298953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP16.primeP5199578714177
  · exact FacP22.primeP5124078182012298953

private theorem hprime_13711 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 3), (1465712328053, 1), (575914355234766017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP1465712328053
  · exact FacP21.primeP575914355234766017

private theorem hprime_13712 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 2), (53, 1), (1267531, 1), (2936547769165447040816497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1267531
  · exact FacP25.primeP2936547769165447040816497

private theorem hprime_13713 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (353, 1), (631, 1), (23357, 1), (14696452276100560058719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP0.primeP631
  · exact FacP1.primeP23357
  · exact FacP24.primeP14696452276100560058719

private theorem hprime_13714 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (55864127321138693, 1), (205017871195231933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP20.primeP55864127321138693
  · exact FacP20.primeP205017871195231933

private theorem hprime_13715 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (705156247, 1), (81973174650955884327067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP11.primeP705156247
  · exact FacP24.primeP81973174650955884327067

private theorem hprime_13716 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (431, 1), (273083, 1), (735581142137, 1), (943796408941, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP4.primeP273083
  · exact FacP15.primeP735581142137
  · exact FacP15.primeP943796408941

private theorem hprime_13717 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3557, 1), (2159813387, 1), (308440203099079560221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3557
  · exact FacP12.primeP2159813387
  · exact FacP23.primeP308440203099079560221

private theorem hprime_13718 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1289, 1), (1838110251787414505370976125031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1289
  · exact FacP28.primeP1838110251787414505370976125031

private theorem hprime_13719 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (277, 1), (937, 1), (11827, 1), (66071, 1), (61146240545114903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP277
  · exact FacP0.primeP937
  · exact FacP1.primeP11827
  · exact FacP3.primeP66071
  · exact FacP20.primeP61146240545114903

private theorem hprime_13720 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (15668703641287, 1), (151167824216044662307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP15668703641287
  · exact FacP23.primeP151167824216044662307

private theorem hprime_13721 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (9457541, 1), (316585560774426734408419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP8.primeP9457541
  · exact FacP25.primeP316585560774426734408419

private theorem hprime_13722 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (67, 1), (2836271, 1), (25539337, 1), (6133782290143307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP6.primeP2836271
  · exact FacP8.primeP25539337
  · exact FacP19.primeP6133782290143307

private theorem hprime_13723 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2367671877346422748186087937366489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2367671877346422748186087937366489

private theorem hprime_13724 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (821, 1), (3634201189, 1), (25595350446541229131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP821
  · exact FacP12.primeP3634201189
  · exact FacP22.primeP25595350446541229131

private theorem hprime_13725 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (349, 1), (27109139, 1), (814866726087155776157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP0.primeP349
  · exact FacP8.primeP27109139
  · exact FacP23.primeP814866726087155776157

private theorem hprime_13726 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (747822630494759, 1), (3164898136730988001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP747822630494759
  · exact FacP21.primeP3164898136730988001

private theorem hprime_13727 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (347875550359, 1), (6803288557503881612101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP347875550359
  · exact FacP24.primeP6803288557503881612101

private theorem hprime_13728 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (60354549865201, 1), (39208333474181940989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP60354549865201
  · exact FacP22.primeP39208333474181940989

private theorem hprime_13729 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (311, 1), (253661, 1), (1306853, 1), (791341752066581917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP4.primeP253661
  · exact FacP6.primeP1306853
  · exact FacP21.primeP791341752066581917

private theorem hprime_13730 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (1483, 1), (10705848139091914064007669727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP1483
  · exact FacP27.primeP10705848139091914064007669727

private theorem hprime_13731 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (33107401849, 1), (351949799025190684687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP13.primeP33107401849
  · exact FacP23.primeP351949799025190684687

private theorem hprime_13732 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (149, 1), (43669, 1), (85667, 1), (1065131, 1), (173201354543039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP2.primeP43669
  · exact FacP3.primeP85667
  · exact FacP6.primeP1065131
  · exact FacP18.primeP173201354543039

private theorem hprime_13733 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2197840784473, 1), (34711547466749373893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP16.primeP2197840784473
  · exact FacP22.primeP34711547466749373893

private theorem hprime_13734 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (674741474232989, 1), (6168963018735119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP18.primeP674741474232989
  · exact FacP19.primeP6168963018735119

private theorem hprime_13735 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (379, 1), (35869, 1), (56929, 1), (160805443021145045689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP2.primeP35869
  · exact FacP2.primeP56929
  · exact FacP23.primeP160805443021145045689

private theorem hprime_13736 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (50087, 1), (1231124240257, 1), (5477894486865403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP50087
  · exact FacP15.primeP1231124240257
  · exact FacP19.primeP5477894486865403

private theorem hprime_13737 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (83, 1), (4261, 1), (44531, 1), (3491235947707926407191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP4261
  · exact FacP2.primeP44531
  · exact FacP24.primeP3491235947707926407191

private theorem hprime_13738 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (193, 1), (9497, 1), (466957, 1), (8842919, 1), (468310922539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP1.primeP9497
  · exact FacP5.primeP466957
  · exact FacP8.primeP8842919
  · exact FacP15.primeP468310922539

private theorem hprime_13739 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (257, 1), (1837046683, 1), (263506742090471280631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP12.primeP1837046683
  · exact FacP23.primeP263506742090471280631

private theorem hprime_13740 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (24329603, 1), (5713854335448596477589139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP8.primeP24329603
  · exact FacP26.primeP5713854335448596477589139

private theorem hprime_13741 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (6619, 1), (68416737827, 1), (497631018437054549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6619
  · exact FacP14.primeP68416737827
  · exact FacP21.primeP497631018437054549

private theorem hprime_13742 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12941, 1), (182595820285799239278644176399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP12941
  · exact FacP28.primeP182595820285799239278644176399

private theorem hprime_13743 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (379531, 1), (6225698467816754905286160719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP379531
  · exact FacP27.primeP6225698467816754905286160719

private theorem hprime_13744 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (3019912757, 1), (25234441105181358786917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP12.primeP3019912757
  · exact FacP24.primeP25234441105181358786917

private theorem hprime_13745 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (8965049, 1), (4319758819839695956748281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP8.primeP8965049
  · exact FacP25.primeP4319758819839695956748281

private theorem hprime_13746 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (6946831, 1), (1137262569346649066028931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP7.primeP6946831
  · exact FacP25.primeP1137262569346649066028931

private theorem hprime_13747 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2361957044762146502039170368512339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2361957044762146502039170368512339

private theorem hprime_13748 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (652999, 1), (17486520157, 1), (1738144136182777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP5.primeP652999
  · exact FacP13.primeP17486520157
  · exact FacP19.primeP1738144136182777

private theorem hprime_13749 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2361618604741209569504063266982659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2361618604741209569504063266982659

private theorem hprime_13750 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2361364790638866160587468851706439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2361364790638866160587468851706439

private theorem hprime_13751 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (911, 1), (2519408977, 1), (1028761999224595646497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP911
  · exact FacP12.primeP2519408977
  · exact FacP23.primeP1028761999224595646497

private theorem hprime_13752 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (61, 1), (337, 1), (2610009317, 1), (1419531829593708031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP337
  · exact FacP12.primeP2610009317
  · exact FacP21.primeP1419531829593708031

private theorem hprime_13753 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (172281215299, 1), (27910887267593565101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP14.primeP172281215299
  · exact FacP22.primeP27910887267593565101

private theorem hprime_13754 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2360688019717170287412586608905639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2360688019717170287412586608905639

private theorem hprime_13755 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (322335899201, 1), (563330445953337830893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP322335899201
  · exact FacP23.primeP563330445953337830893

private theorem hprime_13756 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (1117, 1), (1567, 1), (2503, 1), (1357120412310471042491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP397
  · exact FacP0.primeP1117
  · exact FacP0.primeP1567
  · exact FacP0.primeP2503
  · exact FacP23.primeP1357120412310471042491

private theorem hprime_13757 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (254854526251757170330912248191771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP29.primeP254854526251757170330912248191771

private theorem hprime_13758 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (4005450903997, 1), (84183483500815826821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP4005450903997
  · exact FacP22.primeP84183483500815826821

private theorem hprime_13759 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (60470737, 1), (1915271279, 1), (77488500664661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP9.primeP60470737
  · exact FacP12.primeP1915271279
  · exact FacP17.primeP77488500664661

private theorem hprime_13760 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (181789, 1), (27069649, 1), (68513098323619495907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP181789
  · exact FacP8.primeP27069649
  · exact FacP22.primeP68513098323619495907

private theorem hprime_13761 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (548630980571, 1), (51823237569575174623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP15.primeP548630980571
  · exact FacP22.primeP51823237569575174623

private theorem hprime_13762 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (371173797618457, 1), (219229943067481153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP18.primeP371173797618457
  · exact FacP20.primeP219229943067481153

private theorem hprime_13763 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (7862213, 1), (17654609049203335719074459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP7.primeP7862213
  · exact FacP26.primeP17654609049203335719074459

private theorem hprime_13764 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (919, 1), (5171, 1), (1869193, 1), (2984709475254683383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP919
  · exact FacP0.primeP5171
  · exact FacP6.primeP1869193
  · exact FacP21.primeP2984709475254683383

private theorem hprime_13765 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (113, 1), (857, 1), (1217, 1), (1787, 1), (7058453041, 1), (21652776239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP857
  · exact FacP0.primeP1217
  · exact FacP0.primeP1787
  · exact FacP12.primeP7058453041
  · exact FacP13.primeP21652776239

private theorem hprime_13766 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1613, 1), (122661365903, 1), (11919997261576403801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1613
  · exact FacP14.primeP122661365903
  · exact FacP22.primeP11919997261576403801

private theorem hprime_13767 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (81311178519983818896796224034021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP81311178519983818896796224034021

private theorem hprime_13768 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (42043, 1), (56084000553585799296146711623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP42043
  · exact FacP28.primeP56084000553585799296146711623

private theorem hprime_13769 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (4013, 1), (284989, 1), (107066748533, 1), (2750309402177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4013
  · exact FacP4.primeP284989
  · exact FacP14.primeP107066748533
  · exact FacP16.primeP2750309402177

private theorem hprime_13770 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (479, 1), (61507, 1), (4211164750718224432084577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP479
  · exact FacP2.primeP61507
  · exact FacP25.primeP4211164750718224432084577

private theorem hprime_13771 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8069, 1), (5268162126187, 1), (55448566577820653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8069
  · exact FacP16.primeP5268162126187
  · exact FacP20.primeP55448566577820653

private theorem hprime_13772 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10447057, 1), (225570216980587805607484387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP10447057
  · exact FacP26.primeP225570216980587805607484387

private theorem hprime_13773 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (19, 1), (53, 1), (2531152155174753161331013435619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP28.primeP2531152155174753161331013435619

private theorem hprime_13774 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (598925199923, 1), (3934199751988401306893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP598925199923
  · exact FacP24.primeP3934199751988401306893

private theorem hprime_13775 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (21616964380175539500171820273121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP29.primeP21616964380175539500171820273121

private theorem hprime_13776 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (1587499, 1), (7689599204090379197155187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP6.primeP1587499
  · exact FacP26.primeP7689599204090379197155187

private theorem hprime_13777 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (31, 1), (53, 1), (661, 1), (10243, 1), (123331113777235887929333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP661
  · exact FacP1.primeP10243
  · exact FacP25.primeP123331113777235887929333

private theorem hprime_13778 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (131, 1), (286421, 1), (6289417, 1), (433961343945137429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP4.primeP286421
  · exact FacP7.primeP6289417
  · exact FacP21.primeP433961343945137429

private theorem hprime_13779 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (167, 1), (183373, 1), (108645989, 1), (41643109795574173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP4.primeP183373
  · exact FacP10.primeP108645989
  · exact FacP20.primeP41643109795574173

private theorem hprime_13780 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (20899, 1), (5448607687, 1), (2954515201488735529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP20899
  · exact FacP12.primeP5448607687
  · exact FacP21.primeP2954515201488735529

private theorem hprime_13781 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7649, 1), (307853367973035288686586980111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7649
  · exact FacP28.primeP307853367973035288686586980111

private theorem hprime_13782 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1949, 1), (1979, 1), (45767, 1), (60161, 1), (107713, 1), (294069167387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1949
  · exact FacP0.primeP1979
  · exact FacP2.primeP45767
  · exact FacP2.primeP60161
  · exact FacP3.primeP107713
  · exact FacP15.primeP294069167387

private theorem hprime_13783 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (883, 1), (13037, 1), (4514959, 1), (66848779, 1), (1681555163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP883
  · exact FacP1.primeP13037
  · exact FacP7.primeP4514959
  · exact FacP9.primeP66848779
  · exact FacP11.primeP1681555163

private theorem hprime_13784 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (318949, 1), (6531857, 1), (1130028432558184394713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP318949
  · exact FacP7.primeP6531857
  · exact FacP23.primeP1130028432558184394713

private theorem hprime_13785 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (352589, 1), (1433413, 1), (245149047187010873173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP4.primeP352589
  · exact FacP6.primeP1433413
  · exact FacP23.primeP245149047187010873173

private theorem hprime_13786 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (2417, 1), (17710193, 1), (2189132227, 1), (1932347552519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2417
  · exact FacP8.primeP17710193
  · exact FacP12.primeP2189132227
  · exact FacP16.primeP1932347552519

private theorem hprime_13787 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (6135062724877, 1), (4622367504977276729, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP16.primeP6135062724877
  · exact FacP22.primeP4622367504977276729

private theorem hprime_13788 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4603, 1), (1114811, 1), (307308954579734761425173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4603
  · exact FacP6.primeP1114811
  · exact FacP25.primeP307308954579734761425173

private theorem hprime_13789 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (413587, 1), (5690467347661449662788297297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP413587
  · exact FacP27.primeP5690467347661449662788297297

private theorem hprime_13790 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (331, 1), (2557, 1), (64664252071018328100963889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP0.primeP2557
  · exact FacP26.primeP64664252071018328100963889

private theorem hprime_13791 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (448187, 1), (113497675226931075565774087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP5.primeP448187
  · exact FacP26.primeP113497675226931075565774087

private theorem hprime_13792 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2352743226972428404638573276545359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2352743226972428404638573276545359

private theorem hprime_13793 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (9511, 1), (58495979513809, 1), (103137142107551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP1.primeP9511
  · exact FacP17.primeP58495979513809
  · exact FacP17.primeP103137142107551

private theorem hprime_13794 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (439, 1), (71751321759721, 1), (5744586967091897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP439
  · exact FacP17.primeP71751321759721
  · exact FacP19.primeP5744586967091897

private theorem hprime_13795 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2352194348025177464852250153508109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2352194348025177464852250153508109

private theorem hprime_13796 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (3500957, 1), (61559611, 1), (96571672408126339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP7.primeP3500957
  · exact FacP9.primeP61559611
  · exact FacP20.primeP96571672408126339

private theorem hprime_13797 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1933, 1), (1216665490128251979238513613183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1933
  · exact FacP28.primeP1216665490128251979238513613183

private theorem hprime_13798 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (2131, 1), (6947, 1), (17027, 1), (102551060219789225521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP2131
  · exact FacP0.primeP6947
  · exact FacP1.primeP17027
  · exact FacP23.primeP102551060219789225521

private theorem hprime_13799 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (225461, 1), (2530513, 1), (588792994940777449409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP225461
  · exact FacP6.primeP2530513
  · exact FacP23.primeP588792994940777449409

private theorem hprime_13800 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (17627, 1), (461977, 1), (145741619, 1), (37375662383063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP17627
  · exact FacP5.primeP461977
  · exact FacP10.primeP145741619
  · exact FacP17.primeP37375662383063

private theorem hprime_13801 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (58536053, 1), (6069552473, 1), (34642581850271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP9.primeP58536053
  · exact FacP12.primeP6069552473
  · exact FacP17.primeP34642581850271

private theorem hprime_13802 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3390894957355903, 1), (693268696632972413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP3390894957355903
  · exact FacP21.primeP693268696632972413

private theorem hprime_13803 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (453107, 1), (4123511957, 1), (18778353048694123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP5.primeP453107
  · exact FacP12.primeP4123511957
  · exact FacP20.primeP18778353048694123

private theorem hprime_13804 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (151, 1), (278012061083, 1), (2434449225810130421, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP15.primeP278012061083
  · exact FacP21.primeP2434449225810130421

private theorem hprime_13805 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (11931073525017069082525095261397, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP29.primeP11931073525017069082525095261397

private theorem hprime_13806 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (48725872127, 1), (288739288967015284271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP14.primeP48725872127
  · exact FacP23.primeP288739288967015284271

private theorem hprime_13807 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (1912985077, 1), (29951345581701360193537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP12.primeP1912985077
  · exact FacP24.primeP29951345581701360193537

private theorem hprime_13808 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (2161, 1), (83616167338820602089526383563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2161
  · exact FacP28.primeP83616167338820602089526383563

private theorem hprime_13809 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (159671, 1), (14707983028156988197558893509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP159671
  · exact FacP27.primeP14707983028156988197558893509

private theorem hprime_13810 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (40829, 1), (429932109793, 1), (133761929223427387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP40829
  · exact FacP15.primeP429932109793
  · exact FacP20.primeP133761929223427387

private theorem hprime_13811 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (859, 1), (1123, 1), (78509049939434747157102077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP859
  · exact FacP0.primeP1123
  · exact FacP26.primeP78509049939434747157102077

private theorem hprime_13812 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (9950869699250131, 1), (12417211843367431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP19.primeP9950869699250131
  · exact FacP19.primeP12417211843367431

private theorem hprime_13813 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (765527896097, 1), (30738764250780681091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP15.primeP765527896097
  · exact FacP22.primeP30738764250780681091

private theorem hprime_13814 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6829, 1), (343706687711691996540768438691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6829
  · exact FacP28.primeP343706687711691996540768438691

private theorem hprime_13815 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (1361, 1), (2260159152084037597559390363, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP1361
  · exact FacP27.primeP2260159152084037597559390363

private theorem hprime_13816 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1123, 1), (3061, 1), (75244991, 1), (9073068328428254093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1123
  · exact FacP0.primeP3061
  · exact FacP9.primeP75244991
  · exact FacP22.primeP9073068328428254093

private theorem hprime_13817 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (401029, 1), (110399875394671638965752207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP401029
  · exact FacP26.primeP110399875394671638965752207

private theorem hprime_13818 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (5206987724069, 1), (64360374548324862523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP5206987724069
  · exact FacP22.primeP64360374548324862523

private theorem hprime_13819 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (6033389897, 1), (13406893384344266815993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP12.primeP6033389897
  · exact FacP24.primeP13406893384344266815993

private theorem hprime_13820 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (75656769118452957318793337494439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP75656769118452957318793337494439

private theorem hprime_13821 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2345233371533247679631169241764059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2345233371533247679631169241764059

private theorem hprime_13822 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (26347147548699647842075434866051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP29.primeP26347147548699647842075434866051

private theorem hprime_13823 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (478555291, 1), (53016598771, 1), (7108687596523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP478555291
  · exact FacP14.primeP53016598771
  · exact FacP16.primeP7108687596523

private theorem hprime_13824 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (170833679, 1), (13723972813100656444006271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP170833679
  · exact FacP26.primeP13723972813100656444006271

private theorem hprime_13825 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (691, 1), (74713, 1), (963659, 1), (1092644837277381643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP691
  · exact FacP3.primeP74713
  · exact FacP5.primeP963659
  · exact FacP21.primeP1092644837277381643

private theorem hprime_13826 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2381651, 1), (2617409, 1), (12128776747260129941, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP6.primeP2381651
  · exact FacP6.primeP2617409
  · exact FacP22.primeP12128776747260129941

private theorem hprime_13827 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (3919, 1), (257513899, 1), (80068328236627464841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP3919
  · exact FacP10.primeP257513899
  · exact FacP22.primeP80068328236627464841

private theorem hprime_13828 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (147067027, 1), (15931222123269731109041957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP147067027
  · exact FacP26.primeP15931222123269731109041957

private theorem hprime_13829 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (456752783, 1), (732694072879493650492439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP456752783
  · exact FacP25.primeP732694072879493650492439

private theorem hprime_13830 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (113, 1), (35677356350852526509765743013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP113
  · exact FacP28.primeP35677356350852526509765743013

private theorem hprime_13831 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (197, 1), (22381217, 1), (18317249535616596931559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP8.primeP22381217
  · exact FacP24.primeP18317249535616596931559

private theorem hprime_13832 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (29682721, 1), (80904515357, 1), (975180124415447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP29682721
  · exact FacP14.primeP80904515357
  · exact FacP18.primeP975180124415447

private theorem hprime_13833 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (61, 1), (322597560125352060425405013671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP28.primeP322597560125352060425405013671

private theorem hprime_13834 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (65357, 1), (720370072627, 1), (49732836268510151, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP65357
  · exact FacP15.primeP720370072627
  · exact FacP20.primeP49732836268510151

private theorem hprime_13835 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (31, 1), (53, 1), (107, 1), (3555829, 1), (977914327414604871821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP7.primeP3555829
  · exact FacP23.primeP977914327414604871821

private theorem hprime_13836 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1448878566441107, 1), (52125524595283577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP19.primeP1448878566441107
  · exact FacP20.primeP52125524595283577

private theorem hprime_13837 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (483317, 1), (495434729, 1), (9776746378457275073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP483317
  · exact FacP11.primeP495434729
  · exact FacP22.primeP9776746378457275073

private theorem hprime_13838 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10303, 1), (2337311, 1), (122402771759, 1), (794178216497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10303
  · exact FacP6.primeP2337311
  · exact FacP14.primeP122402771759
  · exact FacP15.primeP794178216497

private theorem hprime_13839 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (67, 1), (89, 1), (599, 1), (3709, 1), (13591712101274396237021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP89
  · exact FacP0.primeP599
  · exact FacP0.primeP3709
  · exact FacP24.primeP13591712101274396237021

private theorem hprime_13840 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (1373, 1), (287087, 1), (950689, 1), (145261844057656307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP1373
  · exact FacP4.primeP287087
  · exact FacP5.primeP950689
  · exact FacP20.primeP145261844057656307

private theorem hprime_13841 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67939, 1), (327917, 1), (70751296979528121192653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP67939
  · exact FacP4.primeP327917
  · exact FacP24.primeP70751296979528121192653

private theorem hprime_13842 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (8028659957, 1), (17146687209680501145461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP12.primeP8028659957
  · exact FacP24.primeP17146687209680501145461

private theorem hprime_13843 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (80697221840920108992064313389241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP80697221840920108992064313389241

private theorem hprime_13844 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (16914253, 1), (211794325181, 1), (12323538233141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP16914253
  · exact FacP14.primeP211794325181
  · exact FacP16.primeP12323538233141

private theorem hprime_13845 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (22054706746129, 1), (106069656906716945971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP22054706746129
  · exact FacP23.primeP106069656906716945971

private theorem hprime_13846 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7247, 1), (1518313, 1), (212512883814423980313749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7247
  · exact FacP6.primeP1518313
  · exact FacP25.primeP212512883814423980313749

private theorem hprime_13847 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (9098376304700948213096061082537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP29.primeP9098376304700948213096061082537

private theorem hprime_13848 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (337234921, 1), (309584950183, 1), (3199417837309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP337234921
  · exact FacP15.primeP309584950183
  · exact FacP16.primeP3199417837309

private theorem hprime_13849 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1576084134801826033082421674957459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1576084134801826033082421674957459

private theorem hprime_13850 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (113, 1), (390310096463170387211511794131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP28.primeP390310096463170387211511794131

private theorem hprime_13851 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (281, 1), (20641673925870314773178605423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP27.primeP20641673925870314773178605423

private theorem hprime_13852 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (1493, 1), (1871, 1), (5209, 1), (8837, 1), (83213783, 1), (1006628851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1493
  · exact FacP0.primeP1871
  · exact FacP0.primeP5209
  · exact FacP0.primeP8837
  · exact FacP9.primeP83213783
  · exact FacP11.primeP1006628851

private theorem hprime_13853 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (151, 1), (19213, 1), (1827181, 1), (61130411, 1), (379616205607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP1.primeP19213
  · exact FacP6.primeP1827181
  · exact FacP9.primeP61130411
  · exact FacP15.primeP379616205607

private theorem hprime_13854 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (31727, 1), (957169, 1), (9128091372067705891429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP2.primeP31727
  · exact FacP5.primeP957169
  · exact FacP24.primeP9128091372067705891429

private theorem hprime_13855 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (12256477, 1), (345610453, 1), (78815543862720827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP12256477
  · exact FacP10.primeP345610453
  · exact FacP20.primeP78815543862720827

private theorem hprime_13856 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1901, 1), (102769, 1), (212125323763, 1), (56387984597597, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1901
  · exact FacP3.primeP102769
  · exact FacP14.primeP212125323763
  · exact FacP17.primeP56387984597597

private theorem hprime_13857 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (221818958828329, 1), (1148080593115726133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP18.primeP221818958828329
  · exact FacP21.primeP1148080593115726133

private theorem hprime_13858 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3754321, 1), (158097089, 1), (3936527734245521461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3754321
  · exact FacP10.primeP158097089
  · exact FacP21.primeP3936527734245521461

private theorem hprime_13859 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (191, 1), (134424425682185648786826896669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP28.primeP134424425682185648786826896669

private theorem hprime_13860 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (347, 1), (6733109123001412262689758908197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP29.primeP6733109123001412262689758908197

private theorem hprime_13861 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (23831, 1), (2280397540077782857760161391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP23831
  · exact FacP27.primeP2280397540077782857760161391

private theorem hprime_13862 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (122930190154828768651019910390511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP122930190154828768651019910390511

private theorem hprime_13863 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (3583, 1), (4561408566679, 1), (20414787529607041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3583
  · exact FacP16.primeP4561408566679
  · exact FacP20.primeP20414787529607041

private theorem hprime_13864 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (937, 1), (148403, 1), (73339786444560208994881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP0.primeP937
  · exact FacP3.primeP148403
  · exact FacP24.primeP73339786444560208994881

private theorem hprime_13865 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (43237, 1), (7925851, 1), (10887132077, 1), (27211471267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP2.primeP43237
  · exact FacP7.primeP7925851
  · exact FacP13.primeP10887132077
  · exact FacP13.primeP27211471267

private theorem hprime_13866 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (301281941, 1), (22206926576002382199421, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP10.primeP301281941
  · exact FacP24.primeP22206926576002382199421

private theorem hprime_13867 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (12223812326139978533302012333279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP29.primeP12223812326139978533302012333279

private theorem hprime_13868 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (3823, 1), (19609, 1), (114883, 1), (883004018526793277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP0.primeP3823
  · exact FacP1.primeP19609
  · exact FacP3.primeP114883
  · exact FacP21.primeP883004018526793277

private theorem hprime_13869 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (7727, 1), (171022143767, 1), (252352913117303753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7727
  · exact FacP14.primeP171022143767
  · exact FacP21.primeP252352913117303753

private theorem hprime_13870 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (396187389888623, 1), (5891872263761083133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP396187389888623
  · exact FacP22.primeP5891872263761083133

private theorem hprime_13871 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (797, 1), (1321, 1), (661373, 1), (115589150733368677591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP797
  · exact FacP0.primeP1321
  · exact FacP5.primeP661373
  · exact FacP23.primeP115589150733368677591

private theorem hprime_13872 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (71248901954557, 1), (32757094121539644877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP71248901954557
  · exact FacP22.primeP32757094121539644877

private theorem hprime_13873 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (337, 1), (123291862607, 1), (3304170753403243553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP14.primeP123291862607
  · exact FacP21.primeP3304170753403243553

private theorem hprime_13874 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (971, 1), (12063933849967, 1), (462139275818027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP0.primeP971
  · exact FacP16.primeP12063933849967
  · exact FacP18.primeP462139275818027

private theorem hprime_13875 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (198941, 1), (104934769, 1), (505715997558449101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP4.primeP198941
  · exact FacP9.primeP104934769
  · exact FacP21.primeP505715997558449101

private theorem hprime_13876 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 2), (557, 1), (3436180315552704212425413133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP27.primeP3436180315552704212425413133

private theorem hprime_13877 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (5457637, 1), (2105692871443086482999999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP7.primeP5457637
  · exact FacP25.primeP2105692871443086482999999

private theorem hprime_13878 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (509408063, 1), (4578304266509533745278903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP509408063
  · exact FacP26.primeP4578304266509533745278903

private theorem hprime_13879 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (193, 1), (3632249473303475997361253032583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP193
  · exact FacP29.primeP3632249473303475997361253032583

private theorem hprime_13880 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (28094539385091897255193526434933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP29.primeP28094539385091897255193526434933

private theorem hprime_13881 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (151, 1), (691, 1), (20312612581, 1), (18033454554739889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP151
  · exact FacP0.primeP691
  · exact FacP13.primeP20312612581
  · exact FacP20.primeP18033454554739889

private theorem hprime_13882 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (67, 1), (367, 1), (1412555153617, 1), (5162332232251781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP367
  · exact FacP15.primeP1412555153617
  · exact FacP19.primeP5162332232251781

private theorem hprime_13883 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2330585859730889404769793478723139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2330585859730889404769793478723139

private theorem hprime_13884 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2330501811239904421597412415504559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2330501811239904421597412415504559

private theorem hprime_13885 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (61, 1), (113, 1), (4222747, 1), (3480674790379221374273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP113
  · exact FacP7.primeP4222747
  · exact FacP24.primeP3480674790379221374273

private theorem hprime_13886 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (7491841661081, 1), (16369255890028076881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP16.primeP7491841661081
  · exact FacP22.primeP16369255890028076881

private theorem hprime_13887 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (53, 1), (449, 1), (30704280331913511677932776689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP28.primeP30704280331913511677932776689

private theorem hprime_13888 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2749, 1), (15361, 1), (575506562941, 1), (13692899663263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2749
  · exact FacP1.primeP15361
  · exact FacP15.primeP575506562941
  · exact FacP17.primeP13692899663263

private theorem hprime_13889 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (96443, 1), (46368793, 1), (520762419392051031541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP96443
  · exact FacP9.primeP46368793
  · exact FacP23.primeP520762419392051031541

private theorem hprime_13890 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4421, 1), (1913051568809, 1), (275327616519662881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4421
  · exact FacP16.primeP1913051568809
  · exact FacP21.primeP275327616519662881

private theorem hprime_13891 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (167, 1), (18614443, 1), (7845305719, 1), (2328656249111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP8.primeP18614443
  · exact FacP12.primeP7845305719
  · exact FacP16.primeP2328656249111

private theorem hprime_13892 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (34259, 1), (272467301, 1), (249432507573367663001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP34259
  · exact FacP10.primeP272467301
  · exact FacP23.primeP249432507573367663001

private theorem hprime_13893 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (10468019, 1), (107091806483, 1), (159757904521639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP10468019
  · exact FacP14.primeP107091806483
  · exact FacP18.primeP159757904521639

private theorem hprime_13894 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (1230340450883689, 1), (8720343304875593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP19.primeP1230340450883689
  · exact FacP19.primeP8720343304875593

private theorem hprime_13895 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (30529, 1), (2828383, 1), (46820309, 1), (575861277423743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP30529
  · exact FacP6.primeP2828383
  · exact FacP9.primeP46820309
  · exact FacP18.primeP575861277423743

private theorem hprime_13896 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (571, 1), (21649, 1), (613432976442134587953703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP0.primeP571
  · exact FacP1.primeP21649
  · exact FacP25.primeP613432976442134587953703

private theorem hprime_13897 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (43271, 1), (5021855539786835155630592497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP43271
  · exact FacP27.primeP5021855539786835155630592497

private theorem hprime_13898 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (25077969850091, 1), (92804605029181560899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP25077969850091
  · exact FacP23.primeP92804605029181560899

private theorem hprime_13899 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (44870123161, 1), (45249906001, 1), (775965747649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP44870123161
  · exact FacP14.primeP45249906001
  · exact FacP15.primeP775965747649

private theorem hprime_13900 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (13935479654052405130183516084517, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP29.primeP13935479654052405130183516084517

private theorem hprime_13901 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (569, 1), (15797, 1), (652099668734963055790159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP397
  · exact FacP0.primeP569
  · exact FacP1.primeP15797
  · exact FacP25.primeP652099668734963055790159

private theorem hprime_13902 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3174793, 1), (732939486548255101923946613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3174793
  · exact FacP27.primeP732939486548255101923946613

private theorem hprime_13903 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2521, 1), (76157, 1), (176672579, 1), (68598723881059543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2521
  · exact FacP3.primeP76157
  · exact FacP10.primeP176672579
  · exact FacP20.primeP68598723881059543

private theorem hprime_13904 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (2081, 1), (6699732235787964429881681903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP2081
  · exact FacP27.primeP6699732235787964429881681903

private theorem hprime_13905 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (56596381, 1), (159782476727, 1), (5982242643899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP9.primeP56596381
  · exact FacP14.primeP159782476727
  · exact FacP16.primeP5982242643899

private theorem hprime_13906 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (26136801829204342001455462746001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP29.primeP26136801829204342001455462746001

private theorem hprime_13907 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (83, 1), (431, 1), (160923622351, 1), (13032719430791243, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP431
  · exact FacP14.primeP160923622351
  · exact FacP19.primeP13032719430791243

private theorem hprime_13908 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (1516199, 1), (112457479, 1), (120694142526051583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP6.primeP1516199
  · exact FacP10.primeP112457479
  · exact FacP20.primeP120694142526051583

private theorem hprime_13909 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (241, 1), (144010388416263849357596059387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP241
  · exact FacP28.primeP144010388416263849357596059387

private theorem hprime_13910 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (499, 1), (133866749356541, 1), (1200216310839569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP499
  · exact FacP18.primeP133866749356541
  · exact FacP19.primeP1200216310839569

private theorem hprime_13911 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2243, 1), (2417, 1), (260441, 1), (1319443, 1), (178260970773559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2243
  · exact FacP0.primeP2417
  · exact FacP4.primeP260441
  · exact FacP6.primeP1319443
  · exact FacP18.primeP178260970773559

private theorem hprime_13912 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (31477, 1), (457669747243, 1), (161352416063730649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP31477
  · exact FacP15.primeP457669747243
  · exact FacP20.primeP161352416063730649

private theorem hprime_13913 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (43, 1), (53, 1), (92791, 1), (1948353123955222745954107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP3.primeP92791
  · exact FacP25.primeP1948353123955222745954107

private theorem hprime_13914 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 2), (53, 1), (983, 1), (1453, 1), (1664227, 1), (72374273, 1), (16061698801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP983
  · exact FacP0.primeP1453
  · exact FacP6.primeP1664227
  · exact FacP9.primeP72374273
  · exact FacP13.primeP16061698801

private theorem hprime_13915 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2323573030883824849243808319632509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2323573030883824849243808319632509

private theorem hprime_13916 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (367, 1), (2856125179, 1), (2216571029494219199873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP12.primeP2856125179
  · exact FacP23.primeP2216571029494219199873

private theorem hprime_13917 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (278269, 1), (16934257051691541896250977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP4.primeP278269
  · exact FacP26.primeP16934257051691541896250977

private theorem hprime_13918 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (14796353919440393111040369926327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP29.primeP14796353919440393111040369926327

private theorem hprime_13919 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (911, 1), (844499, 1), (3019239930478655331102301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP911
  · exact FacP5.primeP844499
  · exact FacP25.primeP3019239930478655331102301

private theorem hprime_13920 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1338217, 1), (1205125979, 1), (1440206526141557563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1338217
  · exact FacP11.primeP1205125979
  · exact FacP21.primeP1440206526141557563

private theorem hprime_13921 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (67, 1), (568271131769253039782783351957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP67
  · exact FacP28.primeP568271131769253039782783351957

private theorem hprime_13922 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (347, 1), (47111, 1), (142028357479079393113304077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP2.primeP47111
  · exact FacP26.primeP142028357479079393113304077

private theorem hprime_13923 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (125453, 1), (18507082677371583172442711563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP125453
  · exact FacP27.primeP18507082677371583172442711563

private theorem hprime_13924 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (569, 1), (10424317, 1), (9546321422122099126273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP569
  · exact FacP8.primeP10424317
  · exact FacP24.primeP9546321422122099126273

private theorem hprime_13925 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (142469, 1), (2674865737147, 1), (264863271783251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP3.primeP142469
  · exact FacP16.primeP2674865737147
  · exact FacP18.primeP264863271783251

private theorem hprime_13926 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (83, 1), (1487, 1), (3855904228213, 1), (168203528701177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP1487
  · exact FacP16.primeP3855904228213
  · exact FacP18.primeP168203528701177

private theorem hprime_13927 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (7039, 1), (1451953142677235883777614503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP0.primeP7039
  · exact FacP27.primeP1451953142677235883777614503

private theorem hprime_13928 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2319798043901236947085111604345209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2319798043901236947085111604345209

private theorem hprime_13929 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (4051, 1), (331989349, 1), (246400846649804318323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4051
  · exact FacP10.primeP331989349
  · exact FacP23.primeP246400846649804318323

private theorem hprime_13930 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (947, 1), (32462809469, 1), (200132582305103869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP947
  · exact FacP13.primeP32462809469
  · exact FacP20.primeP200132582305103869

private theorem hprime_13931 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1193693, 1), (2961387269, 1), (656025962363540917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1193693
  · exact FacP12.primeP2961387269
  · exact FacP21.primeP656025962363540917

private theorem hprime_13932 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (113, 1), (163, 1), (3559, 1), (28524333797, 1), (360230438106599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP113
  · exact FacP0.primeP163
  · exact FacP0.primeP3559
  · exact FacP13.primeP28524333797
  · exact FacP18.primeP360230438106599

private theorem hprime_13933 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (100809749105744324779314812003143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP100809749105744324779314812003143

private theorem hprime_13934 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (109, 1), (1636143014088832512066106950967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP28.primeP1636143014088832512066106950967

private theorem hprime_13935 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (197, 1), (5347, 1), (9803, 1), (13205646491624224485671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP5347
  · exact FacP1.primeP9803
  · exact FacP24.primeP13205646491624224485671

private theorem hprime_13936 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1297, 1), (5520164801, 1), (323763901933904995397, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1297
  · exact FacP12.primeP5520164801
  · exact FacP23.primeP323763901933904995397

private theorem hprime_13937 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (227, 1), (6827, 1), (248265769, 1), (10369269272031539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP227
  · exact FacP0.primeP6827
  · exact FacP10.primeP248265769
  · exact FacP19.primeP10369269272031539

private theorem hprime_13938 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (383, 1), (7499, 1), (239539, 1), (116168697425820087157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP0.primeP7499
  · exact FacP4.primeP239539
  · exact FacP23.primeP116168697425820087157

private theorem hprime_13939 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (4989542155099, 1), (8763743274844807787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP4989542155099
  · exact FacP22.primeP8763743274844807787

private theorem hprime_13940 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (54767, 1), (1106364826429, 1), (626982624888233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP2.primeP54767
  · exact FacP15.primeP1106364826429
  · exact FacP18.primeP626982624888233

private theorem hprime_13941 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (883, 1), (66246689, 1), (39615935765653683055447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP883
  · exact FacP9.primeP66246689
  · exact FacP24.primeP39615935765653683055447

private theorem hprime_13942 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (11762858329520944851153345210797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP29.primeP11762858329520944851153345210797

private theorem hprime_13943 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (3253, 1), (5480935547, 1), (9995458820598020123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3253
  · exact FacP12.primeP5480935547
  · exact FacP22.primeP9995458820598020123

private theorem hprime_13944 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (157329593, 1), (123742706277015266115617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP10.primeP157329593
  · exact FacP25.primeP123742706277015266115617

private theorem hprime_13945 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (8690477, 1), (2665524217, 1), (3225833304810841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP8.primeP8690477
  · exact FacP12.primeP2665524217
  · exact FacP19.primeP3225833304810841

private theorem hprime_13946 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9162984792457, 1), (171873558458186145037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP9162984792457
  · exact FacP23.primeP171873558458186145037

private theorem hprime_13947 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (47250451236913049257323970828561, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP47250451236913049257323970828561

private theorem hprime_13948 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (10685843887, 1), (705705352384522216301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP13.primeP10685843887
  · exact FacP23.primeP705705352384522216301

private theorem hprime_13949 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (89, 1), (109, 1), (11351, 1), (312427, 1), (370247, 1), (25963202744923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP109
  · exact FacP1.primeP11351
  · exact FacP4.primeP312427
  · exact FacP4.primeP370247
  · exact FacP17.primeP25963202744923

private theorem hprime_13950 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (42089, 1), (255413, 1), (215337526045241300225587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP42089
  · exact FacP4.primeP255413
  · exact FacP25.primeP215337526045241300225587

private theorem hprime_13951 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (100642152257923487954824170084383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP100642152257923487954824170084383

private theorem hprime_13952 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (19, 1), (53, 1), (24631, 1), (282911, 1), (27102347, 1), (2508191637037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP1.primeP24631
  · exact FacP4.primeP282911
  · exact FacP8.primeP27102347
  · exact FacP16.primeP2508191637037

private theorem hprime_13953 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (89, 1), (5197, 1), (184211, 1), (936759047720926904057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP5197
  · exact FacP4.primeP184211
  · exact FacP23.primeP936759047720926904057

private theorem hprime_13954 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (372613, 1), (165089003, 1), (170258145503098931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP4.primeP372613
  · exact FacP10.primeP165089003
  · exact FacP20.primeP170258145503098931

private theorem hprime_13955 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1013, 1), (23174941, 1), (14083509983309365006169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1013
  · exact FacP8.primeP23174941
  · exact FacP24.primeP14083509983309365006169

private theorem hprime_13956 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (1301, 1), (480911359, 1), (585999637, 1), (17484088493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP1301
  · exact FacP11.primeP480911359
  · exact FacP11.primeP585999637
  · exact FacP13.primeP17484088493

private theorem hprime_13957 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (396119, 1), (49631273, 1), (2736769119737308829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP5.primeP396119
  · exact FacP9.primeP49631273
  · exact FacP21.primeP2736769119737308829

private theorem hprime_13958 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (19015483, 1), (3923105563202709922906733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP8.primeP19015483
  · exact FacP25.primeP3923105563202709922906733

private theorem hprime_13959 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3659, 1), (430354614608201719057248764171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3659
  · exact FacP28.primeP430354614608201719057248764171

private theorem hprime_13960 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 2), (53, 1), (83, 1), (4050310114996727268553317329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP27.primeP4050310114996727268553317329

private theorem hprime_13961 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (338263, 1), (4655055361035013901589962153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP338263
  · exact FacP27.primeP4655055361035013901589962153

private theorem hprime_13962 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (19, 1), (53, 1), (157, 1), (1279, 1), (1026043, 1), (4962556721575150661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP1279
  · exact FacP6.primeP1026043
  · exact FacP22.primeP4962556721575150661

private theorem hprime_13963 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1176709357, 1), (177859204543, 1), (11045576535989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1176709357
  · exact FacP14.primeP177859204543
  · exact FacP16.primeP11045576535989

private theorem hprime_13964 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2957, 1), (111670226745106196523864588361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2957
  · exact FacP28.primeP111670226745106196523864588361

private theorem hprime_13965 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (261509, 1), (6726539, 1), (1313896864093353006209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP261509
  · exact FacP7.primeP6726539
  · exact FacP23.primeP1313896864093353006209

private theorem hprime_13966 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (74363, 1), (6969481, 1), (3622053319, 1), (1231151994887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP74363
  · exact FacP7.primeP6969481
  · exact FacP12.primeP3622053319
  · exact FacP15.primeP1231151994887

private theorem hprime_13967 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (821, 1), (2089, 1), (2339, 1), (55426448243, 1), (10394105489653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP821
  · exact FacP0.primeP2089
  · exact FacP0.primeP2339
  · exact FacP14.primeP55426448243
  · exact FacP16.primeP10394105489653

private theorem hprime_13968 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (61, 1), (1568509, 1), (1674076447, 1), (497519521696607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP6.primeP1568509
  · exact FacP11.primeP1674076447
  · exact FacP18.primeP497519521696607

private theorem hprime_13969 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (94169, 1), (24539225098073888646033351781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP94169
  · exact FacP28.primeP24539225098073888646033351781

private theorem hprime_13970 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1579, 1), (1463347094464545694581226746241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1579
  · exact FacP28.primeP1463347094464545694581226746241

private theorem hprime_13971 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (25447, 1), (924743358017, 1), (14027031239804113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP25447
  · exact FacP15.primeP924743358017
  · exact FacP19.primeP14027031239804113

private theorem hprime_13972 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (359, 1), (58271035897, 1), (486556008704663329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP0.primeP359
  · exact FacP14.primeP58271035897
  · exact FacP21.primeP486556008704663329

private theorem hprime_13973 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (29191, 1), (381018607, 1), (623652083, 1), (25619922143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP29191
  · exact FacP10.primeP381018607
  · exact FacP11.primeP623652083
  · exact FacP13.primeP25619922143

private theorem hprime_13974 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (4007247958714927, 1), (18597001122477047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP19.primeP4007247958714927
  · exact FacP20.primeP18597001122477047

private theorem hprime_13975 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1574529364078254400980501202574609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1574529364078254400980501202574609

private theorem hprime_13976 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2309830089362516229635575682294189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2309830089362516229635575682294189

private theorem hprime_13977 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (241, 1), (511731487, 1), (125665650077566676533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP241
  · exact FacP11.primeP511731487
  · exact FacP23.primeP125665650077566676533

private theorem hprime_13978 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (113, 1), (24763, 1), (139483, 1), (120738906375229050683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP1.primeP24763
  · exact FacP3.primeP139483
  · exact FacP23.primeP120738906375229050683

private theorem hprime_13979 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (110569, 1), (234713, 1), (12709330065598829474971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP110569
  · exact FacP4.primeP234713
  · exact FacP24.primeP12709330065598829474971

private theorem hprime_13980 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (701, 1), (2287, 1), (7177, 1), (108571, 1), (372810359, 1), (4957315399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP701
  · exact FacP0.primeP2287
  · exact FacP0.primeP7177
  · exact FacP3.primeP108571
  · exact FacP10.primeP372810359
  · exact FacP12.primeP4957315399

private theorem hprime_13981 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (53, 1), (1051, 2), (12366868638284804934982411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1051
  · exact FacP26.primeP12366868638284804934982411

private theorem hprime_13982 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (36991589, 1), (62402456510848360508049251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP36991589
  · exact FacP26.primeP62402456510848360508049251

private theorem hprime_13983 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (349, 1), (163576331, 1), (876135017, 1), (3549680872091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP10.primeP163576331
  · exact FacP11.primeP876135017
  · exact FacP16.primeP3549680872091

private theorem hprime_13984 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (54667, 1), (116356965551, 1), (362821166708488427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP54667
  · exact FacP14.primeP116356965551
  · exact FacP21.primeP362821166708488427

private theorem hprime_13985 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (2013728557899271, 1), (5936762774514563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP19.primeP2013728557899271
  · exact FacP19.primeP5936762774514563

private theorem hprime_13986 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (23, 1), (53, 1), (67, 1), (599, 1), (2999, 1), (3631, 1), (2208889, 1), (2120599042819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP599
  · exact FacP0.primeP2999
  · exact FacP0.primeP3631
  · exact FacP6.primeP2208889
  · exact FacP16.primeP2120599042819

private theorem hprime_13987 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (28387, 1), (28834767751, 1), (2818288174418301547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP28387
  · exact FacP13.primeP28834767751
  · exact FacP21.primeP2818288174418301547

private theorem hprime_13988 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (156326455746883, 1), (14755082540931932473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP156326455746883
  · exact FacP22.primeP14755082540931932473

private theorem hprime_13989 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (44123, 1), (47737, 1), (156434419059294099271577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP44123
  · exact FacP2.primeP47737
  · exact FacP25.primeP156434419059294099271577

private theorem hprime_13990 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (701, 1), (106130279870337597719040425239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP701
  · exact FacP28.primeP106130279870337597719040425239

private theorem hprime_13991 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (941, 1), (114319, 1), (3638951161, 1), (44295488573617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP941
  · exact FacP3.primeP114319
  · exact FacP12.primeP3638951161
  · exact FacP17.primeP44295488573617

private theorem hprime_13992 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (41, 1), (53, 1), (3729731, 1), (175933349, 1), (120221071039117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP7.primeP3729731
  · exact FacP10.primeP175933349
  · exact FacP18.primeP120221071039117

private theorem hprime_13993 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4241, 1), (2622469, 1), (207254604359229568340821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4241
  · exact FacP6.primeP2622469
  · exact FacP25.primeP207254604359229568340821

private theorem hprime_13994 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (32491, 1), (423887, 1), (167330515968616323151117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP32491
  · exact FacP5.primeP423887
  · exact FacP25.primeP167330515968616323151117

private theorem hprime_13995 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (641, 1), (8489639, 1), (253450007, 1), (3987451058917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP419
  · exact FacP0.primeP641
  · exact FacP7.primeP8489639
  · exact FacP10.primeP253450007
  · exact FacP16.primeP3987451058917

private theorem hprime_13996 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (1852789, 1), (4742887417, 1), (4947441560855681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1852789
  · exact FacP12.primeP4742887417
  · exact FacP19.primeP4947441560855681

private theorem hprime_13997 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (6110009, 1), (22180913012315801303196563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP7.primeP6110009
  · exact FacP26.primeP22180913012315801303196563

private theorem hprime_13998 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (89, 2), (81272897, 1), (188350685869410210703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP9.primeP81272897
  · exact FacP23.primeP188350685869410210703

private theorem hprime_13999 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1991387, 1), (1502578873319, 1), (769864389601303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1991387
  · exact FacP15.primeP1502578873319
  · exact FacP18.primeP769864389601303

def facTablePart_34 : List BandCFacEntry := [
  { C := 3380195, D := 1824768, P := 2249233987837, Q := 2083239674880, lo := 872830, hi := 1745657, k := 8710586167465, N0 := 57803386433462686490242557177115643735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (70237, 1), (6568519, 1), (399658680276781228451, 1)], hprime := hprime_13600, heq := rfl },
  { C := 3380195, D := 1824768, P := 2249054024323, Q := 2083072992000, lo := 873101, hi := 1746199, k := 8707185229015, N0 := 57794136966701412459542796337735090985, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (13457, 1), (748057, 1), (1097119259752406410483, 1)], hprime := hprime_13601, heq := rfl },
  { C := 3380195, D := 1824768, P := 2249014032431, Q := 2083035951360, lo := 873162, hi := 1746320, k := 8706429464915, N0 := 57792081630149476615984916263837978285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (4481, 1), (426407, 1), (922861, 1), (4148899, 1), (667161773, 1)], hprime := hprime_13602, heq := rfl },
  { C := 3380195, D := 1824768, P := 2248834068917, Q := 2082869268480, lo := 873433, hi := 1746863, k := 8703028526465, N0 := 57782833067943328054663756438144516735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1091, 1), (24919, 1), (1379963155993, 1), (63868793628137, 1)], hprime := hprime_13603, heq := rfl },
  { C := 3380195, D := 1824768, P := 2248754085133, Q := 2082795187200, lo := 873553, hi := 1747104, k := 8701516998265, N0 := 57778722833411638413307317993956153735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1559, 1), (1637, 1), (3232566827143, 1), (290427920373881, 1)], hprime := hprime_13604, heq := rfl },
  { C := 3380195, D := 1824768, P := 2248654105403, Q := 2082702585600, lo := 873704, hi := 1747406, k := 8699627588015, N0 := 57773585245827736695561451987285947985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (5128660877, 1), (27478254941299487828071, 1)], hprime := hprime_13605, heq := rfl },
  { C := 3380195, D := 1824768, P := 2248634109457, Q := 2082684065280, lo := 873735, hi := 1747466, k := 8699249705965, N0 := 57772557755721717729872236392427273235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1309031226740311, 1), (261448577018875457, 1)], hprime := hprime_13606, heq := rfl },
  { C := 3380195, D := 1824768, P := 2248514133781, Q := 2082572943360, lo := 873916, hi := 1747828, k := 8696982413665, N0 := 57766393006960933580756646068602789535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1061, 1), (2257733101733932915335062770369, 1)], hprime := hprime_13607, heq := rfl },
  { C := 3380195, D := 1824768, P := 2248454145943, Q := 2082517382400, lo := 874006, hi := 1748010, k := 8695848767515, N0 := 57763310755928967706568660135829696485, pe := [(5, 1), (7, 1), (13, 2), (43, 1), (53, 1), (719, 1), (241229, 1), (24705553955973067451171, 1)], hprime := hprime_13608, heq := rfl },
  { C := 3380195, D := 1824768, P := 2248354166213, Q := 2082424780800, lo := 874157, hi := 1748312, k := 8693959357265, N0 := 57758173853614100435321734291043650735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (611069, 1), (9126083, 1), (61355497355452823701, 1)], hprime := hprime_13609, heq := rfl },
  { C := 3380195, D := 1824768, P := 1825659863719, Q := 1690923736320, lo := 8742023, hi := 17484042, k := 705910702315, N0 := 38082311009535684770472376187240939285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (69767, 1), (67240403, 1), (336632213643660937259, 1)], hprime := hprime_13610, heq := rfl },
  { C := 3380195, D := 1824768, P := 2248234190537, Q := 2082313658880, lo := 874339, hi := 1748674, k := 8691692064965, N0 := 57752009872354634866284956948529426235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (31957, 1), (74940025083797887293339660277, 1)], hprime := hprime_13611, heq := rfl },
  { C := 3380195, D := 1824768, P := 2248174202699, Q := 2082258097920, lo := 874429, hi := 1748856, k := 8690558418815, N0 := 57748928005073328282136377506411462785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (67, 1), (116891967259, 1), (5012649692089811623, 1)], hprime := hprime_13612, heq := rfl },
  { C := 3380195, D := 1824768, P := 2247854267563, Q := 2081961772800, lo := 874914, hi := 1749824, k := 8684512306015, N0 := 57732492768384936311581805876534221985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (48598339, 1), (49261952080279286904248201, 1)], hprime := hprime_13613, heq := rfl },
  { C := 3380195, D := 1824768, P := 1825619871827, Q := 1690886695680, lo := 8751200, hi := 17502398, k := 705154938215, N0 := 38080642603291358798076069119615928985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (51497861, 1), (9001304111, 1), (3406609684964809, 1)], hprime := hprime_13614, heq := rfl },
  { C := 3380195, D := 1824768, P := 2247674304049, Q := 2081795089920, lo := 875186, hi := 1750370, k := 8681111367565, N0 := 57723248975651267497893269577554514035, pe := [(5, 1), (7, 1), (13, 2), (53, 2), (863507797, 1), (41310956237, 1), (97389641729, 1)], hprime := hprime_13615, heq := rfl },
  { C := 3380195, D := 1824768, P := 2247514336481, Q := 2081646927360, lo := 875429, hi := 1750855, k := 8678088311165, N0 := 57715032892309708672773609725236412035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (20231, 1), (145451, 1), (24501643, 1), (70778209068067, 1)], hprime := hprime_13616, heq := rfl },
  { C := 3380195, D := 1824768, P := 1791966694709, Q := 1659716997120, lo := 87557752, hi := 175115501, k := 69179448065, N0 := 36689634239475588201596690246533473535, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (353, 1), (971, 1), (8353, 1), (10026372366619257947027, 1)], hprime := hprime_13617, heq := rfl },
  { C := 3380195, D := 1824768, P := 2247254389183, Q := 2081406163200, lo := 875823, hi := 1751644, k := 8673175844515, N0 := 57701683004069318274582233559848667485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (3581, 1), (24547, 1), (1432665720842635305070483, 1)], hprime := hprime_13618, heq := rfl },
  { C := 3380195, D := 1824768, P := 134065252037, Q := 124171185600, lo := 875854, hi := 1751705, k := 517400674385, N0 := 205360287571787875161284404615069615, pe := [(5, 1), (7, 1), (23, 1), (53629, 1), (4353691, 1), (1092605248715450718637, 1)], hprime := hprime_13619, heq := rfl },
  { C := 3380195, D := 1824768, P := 2247134413507, Q := 2081295041280, lo := 876006, hi := 1752008, k := 8670908552215, N0 := 57695522037993604270140792929624746985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (111253, 1), (110832431, 1), (194033291550119184073, 1)], hprime := hprime_13620, heq := rfl },
  { C := 3380195, D := 1824768, P := 2246974445939, Q := 2081146878720, lo := 876249, hi := 1752495, k := 8667885495815, N0 := 57687307928226864650938080743533025785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (3848613147853, 1), (3155168233497507299, 1)], hprime := hprime_13621, heq := rfl },
  { C := 3380195, D := 1824768, P := 2246914458101, Q := 2081091317760, lo := 876340, hi := 1752677, k := 8666751849665, N0 := 57684227787823524871966830509363145535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (39607, 1), (60394566526786599836203084387, 1)], hprime := hprime_13622, heq := rfl },
  { C := 3380195, D := 1824768, P := 2246834474317, Q := 2081017236480, lo := 876462, hi := 1752920, k := 8665240321465, N0 := 57680121061869291596684965694021681735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (35699661176928518260873714999967, 1)], hprime := hprime_13623, heq := rfl },
  { C := 3380195, D := 1824768, P := 1825559883989, Q := 1690831134720, lo := 8765004, hi := 17530005, k := 704021292065, N0 := 38078140062451773284131502534366829535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (167, 1), (28619, 1), (3980516628967999352932451, 1)], hprime := hprime_13624, heq := rfl },
  { C := 3380195, D := 1824768, P := 2246714498641, Q := 2080906114560, lo := 876644, hi := 1753286, k := 8662973029165, N0 := 57673961247045555462361744535763150035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2391621863862556726616700996714209, 1)], hprime := hprime_13625, heq := rfl },
  { C := 3380195, D := 1824768, P := 191287991119, Q := 177170864640, lo := 876718, hi := 1753432, k := 737514318835, N0 := 418080024603070149551268208156644365, pe := [(5, 1), (7, 1), (929, 1), (27045253252327, 1), (475427837370647033, 1)], hprime := hprime_13626, heq := rfl },
  { C := 3380195, D := 1824768, P := 2246654510803, Q := 2080850553600, lo := 876736, hi := 1753468, k := 8661839383015, N0 := 57670881462982113595569943185773032985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (103978006586162524850255466443893, 1)], hprime := hprime_13627, heq := rfl },
  { C := 3380195, D := 1824768, P := 2246534535127, Q := 2080739431680, lo := 876918, hi := 1753834, k := 8659572090715, N0 := 57664722141552082262725958944071096485, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (11779501167241957872780357450613, 1)], hprime := hprime_13628, heq := rfl },
  { C := 3380195, D := 1824768, P := 2246374567559, Q := 2080591269120, lo := 877162, hi := 1754321, k := 8656549034315, N0 := 57656510224646252872319855276008687285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (337, 1), (545742571435540364675974181539, 1)], hprime := hprime_13629, heq := rfl },
  { C := 3380195, D := 1824768, P := 2246314579721, Q := 2080535708160, lo := 877254, hi := 1754504, k := 8655415388165, N0 := 57653430906565754429147333236099799035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (4813, 1), (375331057, 1), (7924850095243635947, 1)], hprime := hprime_13630, heq := rfl },
  { C := 3380195, D := 1824768, P := 2246234595937, Q := 2080461626880, lo := 877376, hi := 1754748, k := 8653903859965, N0 := 57649325277041976268263772679772991235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (95419, 1), (148893541843, 1), (476674078136689, 1)], hprime := hprime_13631, heq := rfl },
  { C := 3380195, D := 1824768, P := 1825499896151, Q := 1690775573760, lo := 8778852, hi := 17557701, k := 702887645915, N0 := 38075637603844471903766808768543829285, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (67, 1), (151, 1), (367, 1), (503, 1), (17253533008186583160323, 1)], hprime := hprime_13632, heq := rfl },
  { C := 3380195, D := 1824768, P := 2245874668909, Q := 2080128261120, lo := 877925, hi := 1755847, k := 8647101983065, N0 := 57630851753295225483044952203676538535, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (10009, 1), (153247, 1), (53963027, 1), (671460304049803, 1)], hprime := hprime_13633, heq := rfl },
  { C := 3380195, D := 1824768, P := 2245834677017, Q := 2080091220480, lo := 877986, hi := 1755969, k := 8646346218965, N0 := 57628799322283995692642578416168264235, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (1223, 1), (2857, 1), (4014706951, 1), (3476687672207201, 1)], hprime := hprime_13634, heq := rfl },
  { C := 3380195, D := 1824768, P := 2245714701341, Q := 2079980098560, lo := 878170, hi := 1756336, k := 8644078926665, N0 := 57622642248536397344315117905446372535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (777431, 1), (1822477, 1), (1686483094720973900807, 1)], hprime := hprime_13635, heq := rfl },
  { C := 3380195, D := 1824768, P := 2245654713503, Q := 2079924537600, lo := 878261, hi := 1756519, k := 8642945280515, N0 := 57619563835011024370521196879224575485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (4273, 1), (3561641105728345839119045899, 1)], hprime := hprime_13636, heq := rfl },
  { C := 3380195, D := 1824768, P := 2245574729719, Q := 2079850456320, lo := 878384, hi := 1756764, k := 8641433752315, N0 := 57615459411560746835475771007813889285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4793, 1), (277868321, 1), (383149813, 1), (4682056812131, 1)], hprime := hprime_13637, heq := rfl },
  { C := 3380195, D := 1824768, P := 2245454754043, Q := 2079739334400, lo := 878567, hi := 1757131, k := 8639166460015, N0 := 57609303050492944311507208265451523985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (151, 1), (190612033828016679338744621983, 1)], hprime := hprime_13638, heq := rfl },
  { C := 3380195, D := 1824768, P := 2245334778367, Q := 2079628212480, lo := 878751, hi := 1757499, k := 8636899167715, N0 := 57603147018354278321858136800793555485, pe := [(5, 1), (7, 1), (13, 2), (31, 2), (53, 1), (743, 1), (85607107891, 1), (3006031764809071, 1)], hprime := hprime_13639, heq := rfl },
  { C := 3380195, D := 1824768, P := 2245234798637, Q := 2079535610880, lo := 878904, hi := 1757805, k := 8635009757465, N0 := 57598017242837369294200188639602773735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (839, 1), (2963, 1), (236111, 1), (3392753279, 1), (38689797943, 1)], hprime := hprime_13640, heq := rfl },
  { C := 3380195, D := 1824768, P := 2245174810799, Q := 2079480049920, lo := 878996, hi := 1757989, k := 8633876111315, N0 := 57594939487170269389045250168789770285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (18341, 1), (186871, 1), (696838503736755511488869, 1)], hprime := hprime_13641, heq := rfl },
  { C := 3380195, D := 1824768, P := 2244814883771, Q := 2079146684160, lo := 879548, hi := 1759093, k := 8627074234415, N0 := 57576474680045636763292948551859832785, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (359, 1), (911, 1), (1559, 1), (2297, 1), (6818152011513206183, 1)], hprime := hprime_13642, heq := rfl },
  { C := 3380195, D := 1824768, P := 1825419912367, Q := 1690701492480, lo := 8797386, hi := 17594769, k := 701376117715, N0 := 38072301120284956493293685910998205485, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (36715834610596469912380778065373, 1)], hprime := hprime_13643, heq := rfl },
  { C := 3380195, D := 1824768, P := 2244674912149, Q := 2079017041920, lo := 879763, hi := 1759523, k := 8624429060065, N0 := 57569294721199930929749150334140821535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3739005463729771, 1), (638480360375418479, 1)], hprime := hprime_13644, heq := rfl },
  { C := 3380195, D := 1824768, P := 2244554936473, Q := 2078905920000, lo := 879947, hi := 1759891, k := 8622161767765, N0 := 57563140827100652413176772174561432235, pe := [(5, 1), (7, 1), (13, 3), (53, 1), (4337, 1), (52036903, 1), (62584912293409899271, 1)], hprime := hprime_13645, heq := rfl },
  { C := 3380195, D := 1824768, P := 2244454956743, Q := 2078813318400, lo := 880101, hi := 1760199, k := 8620272357515, N0 := 57558012833283232946416068434269466485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (190611708958487, 1), (27888336457237153, 1)], hprime := hprime_13646, heq := rfl },
  { C := 3380195, D := 1824768, P := 2244274993229, Q := 2078646635520, lo := 880378, hi := 1760752, k := 8616871419065, N0 := 57548783020037866841305911437726622535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (27864103, 1), (355374914661077897175883, 1)], hprime := hprime_13647, heq := rfl },
  { C := 3380195, D := 1824768, P := 2244215005391, Q := 2078591074560, lo := 880470, hi := 1760937, k := 8615737772915, N0 := 57545706580087313073428938077731206285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (1033, 1), (20123, 1), (208344007291215588472051, 1)], hprime := hprime_13648, heq := rfl },
  { C := 3380195, D := 1824768, P := 2244155017553, Q := 2078535513600, lo := 880562, hi := 1761121, k := 8614604126765, N0 := 57542630222369043439131837537161889235, pe := [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (67, 1), (22917794833519, 1), (5162835854923993, 1)], hprime := hprime_13649, heq := rfl },
  { C := 3380195, D := 1824768, P := 2244035041877, Q := 2078424391680, lo := 880747, hi := 1761491, k := 8612336834465, N0 := 57536477753629356571277254914301552735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (2633, 1), (1229731, 1), (56682849304848663853211, 1)], hprime := hprime_13650, heq := rfl },
  { C := 3380195, D := 1824768, P := 2243975054039, Q := 2078368830720, lo := 880839, hi := 1761676, k := 8611203188315, N0 := 57533401642607939337719772832010533285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3843155293, 1), (620790199998116182530163, 1)], hprime := hprime_13651, heq := rfl },
  { C := 3380195, D := 1824768, P := 2243835082417, Q := 2078239188480, lo := 881055, hi := 1762107, k := 8608558013965, N0 := 57526224370016848534451820048877429235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (331, 1), (379312373361350850374867182001, 1)], hprime := hprime_13652, heq := rfl },
  { C := 3380195, D := 1824768, P := 2243775094579, Q := 2078183627520, lo := 881147, hi := 1762292, k := 8607424367815, N0 := 57523148533103045079493914031340073785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (113, 1), (2029, 1), (5981, 1), (137633, 1), (972198980532076183, 1)], hprime := hprime_13653, heq := rfl },
  { C := 3380195, D := 1824768, P := 2243555139173, Q := 2077979904000, lo := 881487, hi := 1762971, k := 8603267665265, N0 := 57511871167961974443053837199904174735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (167, 2), (191, 1), (5209, 1), (4014780689, 1), (1259327875283, 1)], hprime := hprime_13654, heq := rfl },
  { C := 3380195, D := 1824768, P := 134048732383, Q := 124155884160, lo := 881718, hi := 1763433, k := 513896395075, N0 := 205309679732219846654794938657230525, pe := [(5, 2), (7, 1), (23, 1), (782993, 1), (7098924213923, 1), (9176839192999, 1)], hprime := hprime_13655, heq := rfl },
  { C := 3380195, D := 1824768, P := 2243175216199, Q := 2077628017920, lo := 882074, hi := 1764144, k := 8596087906315, N0 := 57492394686740637876807858924401975285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (149, 1), (1553, 1), (14387, 1), (102305062338587360839183, 1)], hprime := hprime_13656, heq := rfl },
  { C := 3380195, D := 1824768, P := 2243135224307, Q := 2077590977280, lo := 882135, hi := 1764268, k := 8595332142215, N0 := 57490344722697932093801669719676676985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2384007660074556586929366357855139, 1)], hprime := hprime_13657, heq := rfl },
  { C := 3380195, D := 1824768, P := 2243055240523, Q := 2077516896000, lo := 882259, hi := 1764515, k := 8593820614015, N0 := 57486244904255566039229121736127545985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (129419, 1), (635156339018280287529240389, 1)], hprime := hprime_13658, heq := rfl },
  { C := 3380195, D := 1824768, P := 2242815289171, Q := 2077294652160, lo := 882631, hi := 1765258, k := 8589286029415, N0 := 57473946326072831967030121192691877785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (35572054506282292848651282995777, 1)], hprime := hprime_13659, heq := rfl },
  { C := 3380195, D := 1824768, P := 2242715309441, Q := 2077202050560, lo := 882785, hi := 1765568, k := 8587396619165, N0 := 57468822306815812289963270391328040035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107209, 1), (328829, 1), (67599529657686681318269, 1)], hprime := hprime_13660, heq := rfl },
  { C := 3380195, D := 1824768, P := 2242635325657, Q := 2077127969280, lo := 882909, hi := 1765816, k := 8585885090965, N0 := 57464723255874764815469535389089168235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (39243313457, 1), (91134094451, 1), (666296453027, 1)], hprime := hprime_13661, heq := rfl },
  { C := 3380195, D := 1824768, P := 2242575337819, Q := 2077072408320, lo := 883002, hi := 1766001, k := 8584751444815, N0 := 57461649063606644032109085760073796785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (419, 1), (599, 1), (2003, 1), (8501, 1), (5115316505058281957, 1)], hprime := hprime_13662, heq := rfl },
  { C := 3380195, D := 1824768, P := 2242535345927, Q := 2077035367680, lo := 883064, hi := 1766125, k := 8583995680715, N0 := 57459599647779165806302048684855826485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (113, 1), (95093, 1), (13043658377780798405407163, 1)], hprime := hprime_13663, heq := rfl },
  { C := 3380195, D := 1824768, P := 2242455362143, Q := 2076961286400, lo := 883188, hi := 1766374, k := 8582484152515, N0 := 57455500925767254866127804960321351485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (719, 1), (15887, 1), (2343600362815244787960967, 1)], hprime := hprime_13664, heq := rfl },
  { C := 3380195, D := 1824768, P := 2242215410791, Q := 2076739042560, lo := 883561, hi := 1767118, k := 8577949567915, N0 := 57443205636875886137123717193929651285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (105683, 1), (3417523, 1), (507331081689996668827, 1)], hprime := hprime_13665, heq := rfl },
  { C := 3380195, D := 1824768, P := 2242155422953, Q := 2076683481600, lo := 883654, hi := 1767304, k := 8576815921765, N0 := 57440132020233754288822377300896974235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67, 1), (579529, 1), (5270702587, 1), (401339290542901, 1)], hprime := hprime_13666, heq := rfl },
  { C := 3380195, D := 1824768, P := 2242055443223, Q := 2076590880000, lo := 883809, hi := 1767615, k := 8574926511515, N0 := 57435009508568610394053194855678288485, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (947, 1), (32713, 1), (778201, 1), (304237631, 1), (2016919139, 1)], hprime := hprime_13667, heq := rfl },
  { C := 3380195, D := 1824768, P := 1825239948853, Q := 1690534809600, lo := 8839380, hi := 17678757, k := 697975179265, N0 := 38064794566785893687998332807790196735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2671, 1), (233969, 1), (2525829418144316241964411, 1)], hprime := hprime_13668, heq := rfl },
  { C := 3380195, D := 1824768, P := 2241935467547, Q := 2076479758080, lo := 883995, hi := 1767988, k := 8572659219215, N0 := 57428862796088812876789709592644895985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (32027, 1), (58802351623, 1), (66554648600936861, 1)], hprime := hprime_13669, heq := rfl },
  { C := 3380195, D := 1824768, P := 2241875479709, Q := 2076424197120, lo := 884089, hi := 1768174, k := 8571525573065, N0 := 57425789563197340318527776190267348535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (24419, 1), (97519582657582308760258150511, 1)], hprime := hprime_13670, heq := rfl },
  { C := 3380195, D := 1824768, P := 2241755504033, Q := 2076313075200, lo := 884275, hi := 1768548, k := 8569258280765, N0 := 57419643344111247602743527843790551235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2381075817711434692214120997047089, 1)], hprime := hprime_13671, heq := rfl },
  { C := 3380195, D := 1824768, P := 2241635528357, Q := 2076201953280, lo := 884462, hi := 1768921, k := 8566990988465, N0 := 57413497453954291421278770775018150735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (133657, 1), (5170163, 1), (492189962915893379897, 1)], hprime := hprime_13672, heq := rfl },
  { C := 3380195, D := 1824768, P := 2241555544573, Q := 2076127872000, lo := 884587, hi := 1769170, k := 8565479460265, N0 := 57409400376588063152701983439005659735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (125297424351709600167403960057631, 1)], hprime := hprime_13673, heq := rfl },
  { C := 3380195, D := 1824768, P := 2241515552681, Q := 2076090831360, lo := 884649, hi := 1769295, k := 8564723696165, N0 := 57407351892726471774133504983950147035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (113, 1), (482387641, 1), (82869556888846383199, 1)], hprime := hprime_13674, heq := rfl },
  { C := 3380195, D := 1824768, P := 2241315593221, Q := 2075905628160, lo := 884960, hi := 1769918, k := 8560944875665, N0 := 57397110021633742438490264838179911535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 2), (1081979, 1), (1431232074953872173043183, 1)], hprime := hprime_13675, heq := rfl },
  { C := 3380195, D := 1824768, P := 2241255605383, Q := 2075850067200, lo := 885054, hi := 1770105, k := 8559811229515, N0 := 57394037638475872593887017236538722485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (260209, 1), (3645749, 1), (75671671, 1), (33154089738349, 1)], hprime := hprime_13676, heq := rfl },
  { C := 3380195, D := 1824768, P := 2241075641869, Q := 2075683384320, lo := 885335, hi := 1770666, k := 8556410291065, N0 := 57384820982395967861556511348171750535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (5953, 1), (942101, 1), (169570908391, 1), (357459654169, 1)], hprime := hprime_13677, heq := rfl },
  { C := 3380195, D := 1824768, P := 1788667363619, Q := 1656661144320, lo := 885360131, hi := 1770720259, k := 6828909815, N0 := 36554653885367264907732508297881131785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (991, 1), (3793, 1), (403272783371926935277424893, 1)], hprime := hprime_13678, heq := rfl },
  { C := 3380195, D := 1824768, P := 2241035649977, Q := 2075646343680, lo := 885397, hi := 1770791, k := 8555654526965, N0 := 57382772937106558528747354596722100235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6947, 1), (103149919, 1), (3320688014462365866173, 1)], hprime := hprime_13679, heq := rfl },
  { C := 3380195, D := 1824768, P := 2240855686463, Q := 2075479660800, lo := 885678, hi := 1771353, k := 8552253588515, N0 := 57373557185581779265795449722042219485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (366697, 1), (106362201770311196229612067, 1)], hprime := hprime_13680, heq := rfl },
  { C := 3380195, D := 1824768, P := 2240835690517, Q := 2075461140480, lo := 885709, hi := 1771415, k := 8551875706465, N0 := 57372533258874739421900722968981176735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (311, 1), (38333, 1), (11739095631606486742006159, 1)], hprime := hprime_13681, heq := rfl },
  { C := 3380195, D := 1824768, P := 2240675722949, Q := 2075312977920, lo := 885959, hi := 1771915, k := 8548852650065, N0 := 57364342174147557205062400222197231535, pe := [(5, 1), (7, 1), (13, 1), (23, 2), (53, 1), (89, 1), (38151539, 1), (1324332420634820476351, 1)], hprime := hprime_13682, heq := rfl },
  { C := 3380195, D := 1824768, P := 2240555747273, Q := 2075201856000, lo := 886147, hi := 1772290, k := 8546585357765, N0 := 57358199244352829832473064652764402235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (70957259, 1), (33520571247995660774724971, 1)], hprime := hprime_13683, heq := rfl },
  { C := 3380195, D := 1824768, P := 2240255808083, Q := 2074924051200, lo := 886616, hi := 1773229, k := 8540917127015, N0 := 57342843358930983738647500069139064985, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (631, 1), (295541, 1), (18780211, 1), (12810572032724623, 1)], hprime := hprime_13684, heq := rfl },
  { C := 3380195, D := 1824768, P := 2240235812137, Q := 2074905530880, lo := 886647, hi := 1773292, k := 8540539244965, N0 := 57341819706331557673352349380831686235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (81221573, 1), (9752518661, 1), (7030207498019, 1)], hprime := hprime_13685, heq := rfl },
  { C := 3380195, D := 1824768, P := 1825119973177, Q := 1690423687680, lo := 8867605, hi := 17735206, k := 695707886965, N0 := 38059790608947939152367461502782020235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (347, 1), (7453640193217, 1), (7351960022129417, 1)], hprime := hprime_13686, heq := rfl },
  { C := 3380195, D := 1824768, P := 2240115836461, Q := 2074794408960, lo := 886835, hi := 1773668, k := 8538271952665, N0 := 57335677982610330926601148496314978535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (479, 1), (14797, 1), (5934967979, 1), (431458295106607, 1)], hprime := hprime_13687, heq := rfl },
  { C := 3380195, D := 1824768, P := 2240015856731, Q := 2074701807360, lo := 886992, hi := 1773981, k := 8536382542415, N0 := 57330560130774621268024759151908580785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2377381718049953193780831812229259, 1)], hprime := hprime_13688, heq := rfl },
  { C := 3380195, D := 1824768, P := 2239955868893, Q := 2074646246400, lo := 887086, hi := 1774169, k := 8535248896265, N0 := 57327489529316240984318755971166207735, pe := [(5, 1), (7, 4), (13, 1), (53, 1), (383, 1), (397, 1), (45581882434089102902556473, 1)], hprime := hprime_13689, heq := rfl },
  { C := 3380195, D := 1824768, P := 2239875885109, Q := 2074572165120, lo := 887212, hi := 1774420, k := 8533737368065, N0 := 57323395521955287036057220560394753535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (35419, 1), (14211319, 1), (363270896432465642813, 1)], hprime := hprime_13690, heq := rfl },
  { C := 3380195, D := 1824768, P := 2239815897271, Q := 2074516604160, lo := 887306, hi := 1774608, k := 8532603721915, N0 := 57320325112372236397370920624979945285, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (19974431030713209427993288679761, 1)], hprime := hprime_13691, heq := rfl },
  { C := 3380195, D := 1824768, P := 2239655929703, Q := 2074368441600, lo := 887557, hi := 1775110, k := 8529580665515, N0 := 57312137755508601569486832358845830485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (455433163, 1), (8859707739853509963577, 1)], hprime := hprime_13692, heq := rfl },
  { C := 3380195, D := 1824768, P := 2239535954027, Q := 2074257319680, lo := 887745, hi := 1775487, k := 8527313373215, N0 := 57305997621611534738613172649900373985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (3209, 1), (5849, 1), (2735667482417, 1), (6611501860541, 1)], hprime := hprime_13693, heq := rfl },
  { C := 3380195, D := 1824768, P := 2239236014837, Q := 2073979514880, lo := 888217, hi := 1776430, k := 8521645142465, N0 := 57290648725933839999076797717493468735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (118387, 1), (2324911539833, 1), (8631495037169759, 1)], hprime := hprime_13694, heq := rfl },
  { C := 3380195, D := 1824768, P := 2239176026999, Q := 2073923953920, lo := 888311, hi := 1776619, k := 8520511496315, N0 := 57287579193495153451909141189290385285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (1681661, 1), (9797538937, 1), (408453901215979, 1)], hprime := hprime_13695, heq := rfl },
  { C := 3380195, D := 1824768, P := 2238936075647, Q := 2073701710080, lo := 888689, hi := 1777375, k := 8515976911715, N0 := 57275301886063248599037243270739043485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (12435027597053657289848542763729, 1)], hprime := hprime_13696, heq := rfl },
  { C := 3380195, D := 1824768, P := 2238756112133, Q := 2073535027200, lo := 888972, hi := 1777942, k := 8512575973265, N0 := 57266094768928303361971984435799578735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (239539, 1), (29263765747, 1), (3107973875279137, 1)], hprime := hprime_13697, heq := rfl },
  { C := 3380195, D := 1824768, P := 2238736116187, Q := 2073516506880, lo := 889004, hi := 1778005, k := 8512198091215, N0 := 57265071801597911743175773909376359985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (21598987, 1), (2339233543, 1), (528087114656911, 1)], hprime := hprime_13698, heq := rfl },
  { C := 3380195, D := 1824768, P := 2238576148619, Q := 2073368344320, lo := 889256, hi := 1778509, k := 8509175034815, N0 := 57256888391883915327125580975695006785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (691, 1), (52313, 1), (34799783, 1), (51984683, 1), (2792913689, 1)], hprime := hprime_13699, heq := rfl },
  { C := 3380195, D := 1824768, P := 1824999997501, Q := 1690312565760, lo := 8896014, hi := 17792024, k := 693440594665, N0 := 38054786980039121151056081475478240535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (919, 1), (1613, 1), (7716229, 1), (71322959, 1), (148797055529, 1)], hprime := hprime_13700, heq := rfl },
  { C := 3380195, D := 1824768, P := 2238036258077, Q := 2072868295680, lo := 890109, hi := 1780215, k := 8498972219465, N0 := 57229273701294094435899502844390647735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (702851, 1), (4374551, 1), (16148992081, 1), (47795696569, 1)], hprime := hprime_13701, heq := rfl },
  { C := 3380195, D := 1824768, P := 2237976270239, Q := 2072812734720, lo := 890204, hi := 1780405, k := 8497838573315, N0 := 57226205813501090560329302704709548285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (487, 1), (6971, 1), (17443, 1), (40073978556874466562569, 1)], hprime := hprime_13702, heq := rfl },
  { C := 3380195, D := 1824768, P := 2237956274293, Q := 2072794214400, lo := 890236, hi := 1780468, k := 8497460691265, N0 := 57225183202510596853712541062466092735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (341017, 1), (69183050659, 1), (100582907971998863, 1)], hprime := hprime_13703, heq := rfl },
  { C := 3380195, D := 1824768, P := 2237916282401, Q := 2072757173760, lo := 890299, hi := 1780595, k := 8496704927165, N0 := 57223138007940370818338975384454548035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (327398567, 1), (36266186081, 1), (8689162274129, 1)], hprime := hprime_13704, heq := rfl },
  { C := 3380195, D := 1824768, P := 2237856294563, Q := 2072701612800, lo := 890394, hi := 1780784, k := 8495571281015, N0 := 57220070284611935209928520883625646985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (338971418409478008411649660161877, 1)], hprime := hprime_13705, heq := rfl },
  { C := 3380195, D := 1824768, P := 2237836298617, Q := 2072683092480, lo := 890425, hi := 1780848, k := 8495193398965, N0 := 57219047728442964259031674454332924235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1142483, 1), (71615266939364762826893327, 1)], hprime := hprime_13706, heq := rfl },
  { C := 3380195, D := 1824768, P := 2237776310779, Q := 2072627531520, lo := 890520, hi := 1781038, k := 8494059752815, N0 := 57215980114757574162061050379405488785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (12035172263, 1), (40248642503, 1), (288122786443, 1)], hprime := hprime_13707, heq := rfl },
  { C := 3380195, D := 1824768, P := 2237356395913, Q := 2072238604800, lo := 891186, hi := 1782369, k := 8486124229765, N0 := 57194509121463799223503120798844218235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (2131, 1), (5906601401, 1), (1438383396429825449, 1)], hprime := hprime_13708, heq := rfl },
  { C := 3380195, D := 1824768, P := 2237136440507, Q := 2072034881280, lo := 891535, hi := 1783067, k := 8481967527215, N0 := 57183264018788870328233146788914571985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 2), (1532579, 1), (62771065382412459696209, 1)], hprime := hprime_13709, heq := rfl },
  { C := 3380195, D := 1824768, P := 2237116444561, Q := 2072016360960, lo := 891567, hi := 1783130, k := 8481589645165, N0 := 57182241791549035911655791637326246035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (5199578714177, 1), (5124078182012298953, 1)], hprime := hprime_13710, heq := rfl },
  { C := 3380195, D := 1824768, P := 2237076452669, Q := 2071979320320, lo := 891630, hi := 1783257, k := 8480833881065, N0 := 57180197364480128456361038940624960535, pe := [(5, 1), (7, 1), (13, 1), (53, 3), (1465712328053, 1), (575914355234766017, 1)], hprime := hprime_13711, heq := rfl },
  { C := 3380195, D := 1824768, P := 2237016464831, Q := 2071923759360, lo := 891725, hi := 1783448, k := 8479700234915, N0 := 57177130792403670718068803911761448285, pe := [(5, 1), (7, 3), (13, 2), (53, 1), (1267531, 1), (2936547769165447040816497, 1)], hprime := hprime_13712, heq := rfl },
  { C := 3380195, D := 1824768, P := 2236656537803, Q := 2071590393600, lo := 892298, hi := 1784592, k := 8472898358015, N0 := 57158733086822891093492722946528457985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (353, 1), (631, 1), (23357, 1), (14696452276100560058719, 1)], hprime := hprime_13713, heq := rfl },
  { C := 3380195, D := 1824768, P := 187307260529, Q := 173483735040, lo := 8925050, hi := 17850097, k := 70939118285, N0 := 400860056084573739389631762841924915, pe := [(5, 1), (7, 1), (55864127321138693, 1), (205017871195231933, 1)], hprime := hprime_13714, heq := rfl },
  { C := 3380195, D := 1824768, P := 2236516566181, Q := 2071460751360, lo := 892521, hi := 1785038, k := 8470253183665, N0 := 57151579223022016982628566093358259535, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (705156247, 1), (81973174650955884327067, 1)], hprime := hprime_13715, heq := rfl },
  { C := 3380195, D := 1824768, P := 2236356598613, Q := 2071312588800, lo := 892775, hi := 1785548, k := 8467230127265, N0 := 57143403926893388413125824676385360735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (431, 1), (273083, 1), (735581142137, 1), (943796408941, 1)], hprime := hprime_13716, heq := rfl },
  { C := 3380195, D := 1824768, P := 2236336602667, Q := 2071294068480, lo := 892807, hi := 1785611, k := 8466852245215, N0 := 57142382055993451908727918408976797985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3557, 1), (2159813387, 1), (308440203099079560221, 1)], hprime := hprime_13717, heq := rfl },
  { C := 3380195, D := 1824768, P := 2236216626991, Q := 2071182946560, lo := 892998, hi := 1785994, k := 8464584952915, N0 := 57136251022469162527360184049852986285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1289, 1), (1838110251787414505370976125031, 1)], hprime := hprime_13718, heq := rfl },
  { C := 3380195, D := 1824768, P := 2235916687801, Q := 2070905141760, lo := 893477, hi := 1786951, k := 8458916722165, N0 := 57120924877723411411588622492000193035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (277, 1), (937, 1), (11827, 1), (66071, 1), (61146240545114903, 1)], hprime := hprime_13719, heq := rfl },
  { C := 3380195, D := 1824768, P := 2235876695909, Q := 2070868101120, lo := 893541, hi := 1787079, k := 8458160958065, N0 := 57118881547084959070692174054313563535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (15668703641287, 1), (151167824216044662307, 1)], hprime := hprime_13720, heq := rfl },
  { C := 3380195, D := 1824768, P := 2235756720233, Q := 2070756979200, lo := 893732, hi := 1787462, k := 8455893665765, N0 := 57112751774455693070882489593056606235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (9457541, 1), (316585560774426734408419, 1)], hprime := hprime_13721, heq := rfl },
  { C := 3380195, D := 1824768, P := 1824820033987, Q := 1690145882880, lo := 8938977, hi := 17877951, k := 690039656215, N0 := 38047282153418025150938057580218314985, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (67, 1), (2836271, 1), (25539337, 1), (6133782290143307, 1)], hprime := hprime_13722, heq := rfl },
  { C := 3380195, D := 1824768, P := 2235436785097, Q := 2070460654080, lo := 894244, hi := 1788485, k := 8449847552965, N0 := 57096407322208984572507510609592882235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2367671877346422748186087937366489, 1)], hprime := hprime_13723, heq := rfl },
  { C := 3380195, D := 1824768, P := 2235316809421, Q := 2070349532160, lo := 894436, hi := 1788869, k := 8447580260665, N0 := 57090278755653219198535960833252046535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (821, 1), (3634201189, 1), (25595350446541229131, 1)], hprime := hprime_13724, heq := rfl },
  { C := 3380195, D := 1824768, P := 2235036866177, Q := 2070090247680, lo := 894884, hi := 1789766, k := 8442289911965, N0 := 57075980046191964292733699657307195235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (349, 1), (27109139, 1), (814866726087155776157, 1)], hprime := hprime_13725, heq := rfl },
  { C := 3380195, D := 1824768, P := 2235016870231, Q := 2070071727360, lo := 894916, hi := 1789830, k := 8441912029915, N0 := 57074958778328778101254860732356693285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (747822630494759, 1), (3164898136730988001, 1)], hprime := hprime_13726, heq := rfl },
  { C := 3380195, D := 1824768, P := 2234976878339, Q := 2070034686720, lo := 894981, hi := 1789958, k := 8441156265815, N0 := 57072916270013167096157140488931055785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (347875550359, 1), (6803288557503881612101, 1)], hprime := hprime_13727, heq := rfl },
  { C := 3380195, D := 1824768, P := 2234836906717, Q := 2069905044480, lo := 895205, hi := 1790407, k := 8438511091465, N0 := 57065767778721523045844674504932671735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (60354549865201, 1), (39208333474181940989, 1)], hprime := hprime_13728, heq := rfl },
  { C := 3380195, D := 1824768, P := 2234616951311, Q := 2069701320960, lo := 895558, hi := 1791113, k := 8434354388915, N0 := 57054535339818350721875114686622302285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (311, 1), (253661, 1), (1306853, 1), (791341752066581917, 1)], hprime := hprime_13729, heq := rfl },
  { C := 3380195, D := 1824768, P := 2234476979689, Q := 2069571678720, lo := 895783, hi := 1791563, k := 8431709214565, N0 := 57047387999778684541680868174589307035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (1483, 1), (10705848139091914064007669727, 1)], hprime := hprime_13730, heq := rfl },
  { C := 3380195, D := 1824768, P := 2234357004013, Q := 2069460556800, lo := 895976, hi := 1791948, k := 8429441922265, N0 := 57041262064656011442265248619883645735, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (33107401849, 1), (351949799025190684687, 1)], hprime := hprime_13731, heq := rfl },
  { C := 3380195, D := 1824768, P := 2234237028337, Q := 2069349434880, lo := 896169, hi := 1792334, k := 8427174629965, N0 := 57035136458462474877169120342882381235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (149, 1), (43669, 1), (85667, 1), (1065131, 1), (173201354543039, 1)], hprime := hprime_13732, heq := rfl },
  { C := 3380195, D := 1824768, P := 2234177040499, Q := 2069293873920, lo := 896265, hi := 1792527, k := 8426040983815, N0 := 57032073778714132794990865433520897785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2197840784473, 1), (34711547466749373893, 1)], hprime := hprime_13733, heq := rfl },
  { C := 3380195, D := 1824768, P := 1824720054257, Q := 1690053281280, lo := 8963029, hi := 17926055, k := 688150245965, N0 := 38043113125087410114794216380619853235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (674741474232989, 1), (6168963018735119, 1)], hprime := hprime_13734, heq := rfl },
  { C := 3380195, D := 1824768, P := 2233957085093, Q := 2069090150400, lo := 896619, hi := 1793235, k := 8421884281265, N0 := 57020844656513087192076175998729862735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (379, 1), (35869, 1), (56929, 1), (160805443021145045689, 1)], hprime := hprime_13735, heq := rfl },
  { C := 3380195, D := 1824768, P := 2233937089147, Q := 2069071630080, lo := 896651, hi := 1793300, k := 8421506399215, N0 := 57019823882043605802076573990335955985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (50087, 1), (1231124240257, 1), (5477894486865403, 1)], hprime := hprime_13736, heq := rfl },
  { C := 3380195, D := 1824768, P := 2233837109417, Q := 2068979028480, lo := 896812, hi := 1793622, k := 8419616988965, N0 := 57014720146750005741378351980743254235, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (83, 1), (4261, 1), (44531, 1), (3491235947707926407191, 1)], hprime := hprime_13737, heq := rfl },
  { C := 3380195, D := 1824768, P := 2233777121579, Q := 2068923467520, lo := 896909, hi := 1793815, k := 8418483342815, N0 := 57011658015216891216399249200889098785, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (193, 1), (9497, 1), (466957, 1), (8842919, 1), (468310922539, 1)], hprime := hprime_13738, heq := rfl },
  { C := 3380195, D := 1824768, P := 2233577162119, Q := 2068738264320, lo := 897232, hi := 1794460, k := 8414704522315, N0 := 57001451504006339320101321408341519285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (257, 1), (1837046683, 1), (263506742090471280631, 1)], hprime := hprime_13739, heq := rfl },
  { C := 3380195, D := 1824768, P := 2233357206713, Q := 2068534540800, lo := 897587, hi := 1795170, k := 8410547819765, N0 := 56990225396989045281781968685840788235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (24329603, 1), (5713854335448596477589139, 1)], hprime := hprime_13740, heq := rfl },
  { C := 3380195, D := 1824768, P := 1824660066419, Q := 1689997720320, lo := 8977524, hi := 17955045, k := 687016599815, N0 := 38040611817732086604547742086762241785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (6619, 1), (68416737827, 1), (497631018437054549, 1)], hprime := hprime_13741, heq := rfl },
  { C := 3380195, D := 1824768, P := 2233217235091, Q := 2068404898560, lo := 897813, hi := 1795623, k := 8407902645415, N0 := 56983082086331301647001490325686653785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12941, 1), (182595820285799239278644176399, 1)], hprime := hprime_13742, heq := rfl },
  { C := 3380195, D := 1824768, P := 2233157247253, Q := 2068349337600, lo := 897910, hi := 1795816, k := 8406768999265, N0 := 56980020804531789835681073346568856735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (379531, 1), (6225698467816754905286160719, 1)], hprime := hprime_13743, heq := rfl },
  { C := 3380195, D := 1824768, P := 2232937291847, Q := 2068145614080, lo := 898265, hi := 1796528, k := 8402612296715, N0 := 56968796808143121892578456322671338485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (3019912757, 1), (25234441105181358786917, 1)], hprime := hprime_13744, heq := rfl },
  { C := 3380195, D := 1824768, P := 2232917295901, Q := 2068127093760, lo := 898298, hi := 1796593, k := 8402234414665, N0 := 56967776499656583926198133624358660535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (8965049, 1), (4319758819839695956748281, 1)], hprime := hprime_13745, heq := rfl },
  { C := 3380195, D := 1824768, P := 2232857308063, Q := 2068071532800, lo := 898395, hi := 1796787, k := 8401100768515, N0 := 56964715629018492782777080742371359485, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (6946831, 1), (1137262569346649066028931, 1)], hprime := hprime_13746, heq := rfl },
  { C := 3380195, D := 1824768, P := 2232737332387, Q := 2067960410880, lo := 898589, hi := 1797175, k := 8398833476215, N0 := 56958594134439162896674593436675054985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2361957044762146502039170368512339, 1)], hprime := hprime_13747, heq := rfl },
  { C := 3380195, D := 1824768, P := 2232677344549, Q := 2067904849920, lo := 898686, hi := 1797370, k := 8397699830065, N0 := 56955533510497924153993159012966051535, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (652999, 1), (17486520157, 1), (1738144136182777, 1)], hprime := hprime_13748, heq := rfl },
  { C := 3380195, D := 1824768, P := 2232577364819, Q := 2067812248320, lo := 898848, hi := 1797693, k := 8395810419815, N0 := 56950432653334268768590485683286821785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2361618604741209569504063266982659, 1)], hprime := hprime_13749, heq := rfl },
  { C := 3380195, D := 1824768, P := 2232457389143, Q := 2067701126400, lo := 899043, hi := 1798082, k := 8393543127515, N0 := 56944311926256257462566811358900776485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2361364790638866160587468851706439, 1)], hprime := hprime_13750, heq := rfl },
  { C := 3380195, D := 1824768, P := 2232377405359, Q := 2067627045120, lo := 899172, hi := 1798342, k := 8392031599315, N0 := 56940231624275992444284079185812522285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (911, 1), (2519408977, 1), (1028761999224595646497, 1)], hprime := hprime_13751, heq := rfl },
  { C := 3380195, D := 1824768, P := 2232317417521, Q := 2067571484160, lo := 899270, hi := 1798537, k := 8390897953165, N0 := 56937171493728458503081881678660114035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (61, 1), (337, 1), (2610009317, 1), (1419531829593708031, 1)], hprime := hprime_13752, heq := rfl },
  { C := 3380195, D := 1824768, P := 2232277425629, Q := 2067534443520, lo := 899335, hi := 1798666, k := 8390142189065, N0 := 56935131452381371505380346018017452535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (172281215299, 1), (27910887267593565101, 1)], hprime := hprime_13753, heq := rfl },
  { C := 3380195, D := 1824768, P := 2232137454007, Q := 2067404801280, lo := 899562, hi := 1799121, k := 8387497014715, N0 := 56927991595479561480954526073759484485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2360688019717170287412586608905639, 1)], hprime := hprime_13754, heq := rfl },
  { C := 3380195, D := 1824768, P := 2232077466169, Q := 2067349240320, lo := 899659, hi := 1799316, k := 8386363368565, N0 := 56924931793861164074071819844311473035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (322335899201, 1), (563330445953337830893, 1)], hprime := hprime_13755, heq := rfl },
  { C := 3380195, D := 1824768, P := 2232017478331, Q := 2067293679360, lo := 899757, hi := 1799510, k := 8385229722415, N0 := 56921872074475050800768986434289560785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (1117, 1), (1567, 1), (2503, 1), (1357120412310471042491, 1)], hprime := hprime_13756, heq := rfl },
  { C := 3380195, D := 1824768, P := 133999173421, Q := 124109979840, lo := 899799, hi := 1799595, k := 503383557145, N0 := 205157893632664522116384359794375655, pe := [(5, 1), (7, 1), (23, 1), (254854526251757170330912248191771, 1)], hprime := hprime_13757, heq := rfl },
  { C := 3380195, D := 1824768, P := 2231977486439, Q := 2067256638720, lo := 899822, hi := 1799640, k := 8384473958315, N0 := 56919832307235577581667026838400563285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (4005450903997, 1), (84183483500815826821, 1)], hprime := hprime_13758, heq := rfl },
  { C := 3380195, D := 1824768, P := 2231957490493, Q := 2067238118400, lo := 899854, hi := 1799705, k := 8384096076265, N0 := 56918812437321221661046025843693747735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (60470737, 1), (1915271279, 1), (77488500664661, 1)], hprime := hprime_13759, heq := rfl },
  { C := 3380195, D := 1824768, P := 2231837514817, Q := 2067126996480, lo := 900049, hi := 1800095, k := 8381828783965, N0 := 56912693409710415782339723120780419235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (181789, 1), (27069649, 1), (68513098323619495907, 1)], hprime := hprime_13760, heq := rfl },
  { C := 3380195, D := 1824768, P := 2231737535087, Q := 2067034394880, lo := 900212, hi := 1800421, k := 8379939373715, N0 := 56907594471300056847134082244376837485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (548630980571, 1), (51823237569575174623, 1)], hprime := hprime_13761, heq := rfl },
  { C := 3380195, D := 1824768, P := 2231717539141, Q := 2067015874560, lo := 900244, hi := 1800486, k := 8379561491665, N0 := 56906574711028746437952911675571487535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (371173797618457, 1), (219229943067481153, 1)], hprime := hprime_13762, heq := rfl },
  { C := 3380195, D := 1824768, P := 2231657551303, Q := 2066960313600, lo := 900342, hi := 1800681, k := 8378427845515, N0 := 56903515485036337966129315182106170485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (7862213, 1), (17654609049203335719074459, 1)], hprime := hprime_13763, heq := rfl },
  { C := 3380195, D := 1824768, P := 2231617559411, Q := 2066923272960, lo := 900407, hi := 1800811, k := 8377672081415, N0 := 56901476046726001281346846863921569785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (919, 1), (5171, 1), (1869193, 1), (2984709475254683383, 1)], hprime := hprime_13764, heq := rfl },
  { C := 3380195, D := 1824768, P := 1824520094797, Q := 1689868078080, lo := 9011532, hi := 18023060, k := 684371425465, N0 := 38034775753695214489005474143307089735, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (113, 1), (857, 1), (1217, 1), (1787, 1), (7058453041, 1), (21652776239, 1)], hprime := hprime_13765, heq := rfl },
  { C := 3380195, D := 1824768, P := 2231057672923, Q := 2066404704000, lo := 901319, hi := 1802636, k := 8367091384015, N0 := 56872927747887880594786355315888455985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1613, 1), (122661365903, 1), (11919997261576403801, 1)], hprime := hprime_13766, heq := rfl },
  { C := 3380195, D := 1824768, P := 2230877709409, Q := 2066238021120, lo := 901613, hi := 1803224, k := 8363690445565, N0 := 56863753030272883988190987334832076035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (81311178519983818896796224034021, 1)], hprime := hprime_13767, heq := rfl },
  { C := 3380195, D := 1824768, P := 2230837717517, Q := 2066200980480, lo := 901679, hi := 1803354, k := 8362934681465, N0 := 56861714304642343127767416785007001735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (42043, 1), (56084000553585799296146711623, 1)], hprime := hprime_13768, heq := rfl },
  { C := 3380195, D := 1824768, P := 2230577770219, Q := 2065960216320, lo := 902103, hi := 1804204, k := 8358022214815, N0 := 56848463478893572315462830421593426785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (4013, 1), (284989, 1), (107066748533, 1), (2750309402177, 1)], hprime := hprime_13769, heq := rfl },
  { C := 3380195, D := 1824768, P := 2230537778327, Q := 2065923175680, lo := 902169, hi := 1804335, k := 8357266450715, N0 := 56846425027370645233638835936522016485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (479, 1), (61507, 1), (4211164750718224432084577, 1)], hprime := hprime_13770, heq := rfl },
  { C := 3380195, D := 1824768, P := 2230417802651, Q := 2065812053760, lo := 902365, hi := 1804727, k := 8354999158415, N0 := 56840309892087955011046513333110716785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8069, 1), (5268162126187, 1), (55448566577820653, 1)], hprime := hprime_13771, heq := rfl },
  { C := 3380195, D := 1824768, P := 2230177851299, Q := 2065589809920, lo := 902758, hi := 1805513, k := 8350464573815, N0 := 56828080608309984168820341959401307785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10447057, 1), (225570216980587805607484387, 1)], hprime := hprime_13772, heq := rfl },
  { C := 3380195, D := 1824768, P := 2230157855353, Q := 2065571289600, lo := 902791, hi := 1805578, k := 8350086691765, N0 := 56827061560718469583998069158955484235, pe := [(5, 1), (7, 3), (13, 1), (19, 1), (53, 1), (2531152155174753161331013435619, 1)], hprime := hprime_13773, heq := rfl },
  { C := 3380195, D := 1824768, P := 2230057875623, Q := 2065478688000, lo := 902955, hi := 1805906, k := 8348197281515, N0 := 56821966459814703549186493189103198485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (598925199923, 1), (3934199751988401306893, 1)], hprime := hprime_13774, heq := rfl },
  { C := 3380195, D := 1824768, P := 2230037879677, Q := 2065460167680, lo := 902987, hi := 1805972, k := 8347819399465, N0 := 56820947467044711720084135601608107735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (21616964380175539500171820273121, 1)], hprime := hprime_13775, heq := rfl },
  { C := 3380195, D := 1824768, P := 2229917904001, Q := 2065349045760, lo := 903184, hi := 1806365, k := 8345552107165, N0 := 56814833702300090390489693321965128035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (1587499, 1), (7689599204090379197155187, 1)], hprime := hprime_13776, heq := rfl },
  { C := 3380195, D := 1824768, P := 2229737940487, Q := 2065182362880, lo := 903479, hi := 1806956, k := 8342151168715, N0 := 56805663671925289397947076048196402485, pe := [(5, 1), (7, 2), (13, 2), (31, 1), (53, 1), (661, 1), (10243, 1), (123331113777235887929333, 1)], hprime := hprime_13777, heq := rfl },
  { C := 3380195, D := 1824768, P := 2229637960757, Q := 2065089761280, lo := 903644, hi := 1807284, k := 8340261758465, N0 := 56800569530398171588234016304981940735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (131, 1), (286421, 1), (6289417, 1), (433961343945137429, 1)], hprime := hprime_13778, heq := rfl },
  { C := 3380195, D := 1824768, P := 2229617964811, Q := 2065071240960, lo := 903676, hi := 1807350, k := 8339883876415, N0 := 56799550729503509404151361962814414785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (167, 1), (183373, 1), (108645989, 1), (41643109795574173, 1)], hprime := hprime_13779, heq := rfl },
  { C := 3380195, D := 1824768, P := 2229457997243, Q := 2064923078400, lo := 903939, hi := 1807875, k := 8336860820015, N0 := 56791400651275348465809618503178603985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (20899, 1), (5448607687, 1), (2954515201488735529, 1)], hprime := hprime_13780, heq := rfl },
  { C := 3380195, D := 1824768, P := 2229338021567, Q := 2064811956480, lo := 904136, hi := 1808270, k := 8334593527715, N0 := 56785288476354887052092717399106875485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7649, 1), (307853367973035288686586980111, 1)], hprime := hprime_13781, heq := rfl },
  { C := 3380195, D := 1824768, P := 2229318025621, Q := 2064793436160, lo := 904169, hi := 1808336, k := 8334215645665, N0 := 56784269812514031757309851089316181535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1949, 1), (1979, 1), (45767, 1), (60161, 1), (107713, 1), (294069167387, 1)], hprime := hprime_13782, heq := rfl },
  { C := 3380195, D := 1824768, P := 2229218045891, Q := 2064700834560, lo := 904334, hi := 1808665, k := 8332326235415, N0 := 56779176630363562172695307572739543785, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (883, 1), (13037, 1), (4514959, 1), (66848779, 1), (1681555163, 1)], hprime := hprime_13783, heq := rfl },
  { C := 3380195, D := 1824768, P := 2229078074269, Q := 2064571192320, lo := 904564, hi := 1809125, k := 8329681061065, N0 := 56772046559103564044274353140187380535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (318949, 1), (6531857, 1), (1130028432558184394713, 1)], hprime := hprime_13784, heq := rfl },
  { C := 3380195, D := 1824768, P := 2229018086431, Q := 2064515631360, lo := 904663, hi := 1809323, k := 8328547414915, N0 := 56768990951331657449965160701470428285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (352589, 1), (1433413, 1), (245149047187010873173, 1)], hprime := hprime_13785, heq := rfl },
  { C := 3380195, D := 1824768, P := 2228958098593, Q := 2064460070400, lo := 904762, hi := 1809521, k := 8327413768765, N0 := 56765935425792034989235841082179575235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (2417, 1), (17710193, 1), (2189132227, 1), (1932347552519, 1)], hprime := hprime_13786, heq := rfl },
  { C := 3380195, D := 1824768, P := 2228858118863, Q := 2064367468800, lo := 904926, hi := 1809850, k := 8325524358515, N0 := 56760843065964406740420025759863929485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (6135062724877, 1), (4622367504977276729, 1)], hprime := hprime_13787, heq := rfl },
  { C := 3380195, D := 1824768, P := 1824360127229, Q := 1689719915520, lo := 9050721, hi := 18101439, k := 681348369065, N0 := 38028106514439731057013462908865672535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4603, 1), (1114811, 1), (307308954579734761425173, 1)], hprime := hprime_13788, heq := rfl },
  { C := 3380195, D := 1824768, P := 2228738143187, Q := 2064256346880, lo := 905124, hi := 1810246, k := 8323257066215, N0 := 56754732535689627998300581044314184985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (413587, 1), (5690467347661449662788297297, 1)], hprime := hprime_13789, heq := rfl },
  { C := 3380195, D := 1824768, P := 2228678155349, Q := 2064200785920, lo := 905223, hi := 1810443, k := 8322123420065, N0 := 56751677393900664827610667915678461535, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (331, 1), (2557, 1), (64664252071018328100963889, 1)], hprime := hprime_13790, heq := rfl },
  { C := 3380195, D := 1824768, P := 1824340131283, Q := 1689701395200, lo := 9055644, hi := 18111285, k := 680970487015, N0 := 38027272900648937694804397914273544985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (448187, 1), (113497675226931075565774087, 1)], hprime := hprime_13791, heq := rfl },
  { C := 3380195, D := 1824768, P := 2228378216159, Q := 2063922981120, lo := 905718, hi := 1811434, k := 8316455189315, N0 := 56736402918440110977859194563891332285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2352743226972428404638573276545359, 1)], hprime := hprime_13792, heq := rfl },
  { C := 3380195, D := 1824768, P := 2228318228321, Q := 2063867420160, lo := 905817, hi := 1811632, k := 8315321543165, N0 := 56733348270044852608648518351812204035, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (9511, 1), (58495979513809, 1), (103137142107551, 1)], hprime := hprime_13793, heq := rfl },
  { C := 3380195, D := 1824768, P := 2228178256699, Q := 2063737777920, lo := 906049, hi := 1812094, k := 8312676368815, N0 := 56726221076914799155523112599173512785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (439, 1), (71751321759721, 1), (5744586967091897, 1)], hprime := hprime_13794, heq := rfl },
  { C := 3380195, D := 1824768, P := 2228118268861, Q := 2063682216960, lo := 906148, hi := 1812293, k := 8311542722665, N0 := 56723166702627154564912012451848048535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2352194348025177464852250153508109, 1)], hprime := hprime_13795, heq := rfl },
  { C := 3380195, D := 1824768, P := 2227958301293, Q := 2063534054400, lo := 906412, hi := 1812822, k := 8308519666265, N0 := 56715022106551269198561790287285517735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (3500957, 1), (61559611, 1), (96571672408126339, 1)], hprime := hprime_13796, heq := rfl },
  { C := 3380195, D := 1824768, P := 2227938305347, Q := 2063515534080, lo := 906446, hi := 1812888, k := 8308141784215, N0 := 56714004073157925594557948926428250985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1933, 1), (1216665490128251979238513613183, 1)], hprime := hprime_13797, heq := rfl },
  { C := 3380195, D := 1824768, P := 1824300139391, Q := 1689664354560, lo := 9065507, hi := 18131011, k := 680214722915, N0 := 38025605700478112348246225531564656285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (2131, 1), (6947, 1), (17027, 1), (102551060219789225521, 1)], hprime := hprime_13798, heq := rfl },
  { C := 3380195, D := 1824768, P := 2227778337779, Q := 2063367371520, lo := 906710, hi := 1813418, k := 8305118727815, N0 := 56705860134940313296846709317274513785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (225461, 1), (2530513, 1), (588792994940777449409, 1)], hprime := hprime_13799, heq := rfl },
  { C := 3380195, D := 1824768, P := 2227538386427, Q := 2063145127680, lo := 907108, hi := 1814213, k := 8300584143215, N0 := 56693645324044349964678154162558563985, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (17627, 1), (461977, 1), (145741619, 1), (37375662383063, 1)], hprime := hprime_13800, heq := rfl },
  { C := 3380195, D := 1824768, P := 2227478398589, Q := 2063089566720, lo := 907208, hi := 1814412, k := 8299450497065, N0 := 56690591826901069465585697422444824535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (58536053, 1), (6069552473, 1), (34642581850271, 1)], hprime := hprime_13801, heq := rfl },
  { C := 3380195, D := 1824768, P := 2227458402643, Q := 2063071046400, lo := 907241, hi := 1814478, k := 8299072615015, N0 := 56689574012793816884461516913390488985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3390894957355903, 1), (693268696632972413, 1)], hprime := hprime_13802, heq := rfl },
  { C := 3380195, D := 1824768, P := 2227418410751, Q := 2063034005760, lo := 907307, hi := 1814611, k := 8298316850915, N0 := 56687538411990073100073113501757184285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (453107, 1), (4123511957, 1), (18778353048694123, 1)], hprime := hprime_13803, heq := rfl },
  { C := 3380195, D := 1824768, P := 2227338426967, Q := 2062959924480, lo := 907440, hi := 1814876, k := 8296805322715, N0 := 56683467320025631042736137104392040485, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (151, 1), (278012061083, 1), (2434449225810130421, 1)], hprime := hprime_13804, heq := rfl },
  { C := 3380195, D := 1824768, P := 2227278439129, Q := 2062904363520, lo := 907539, hi := 1815076, k := 8295671676565, N0 := 56680414096989964322243256429031965035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (11931073525017069082525095261397, 1)], hprime := hprime_13805, heq := rfl },
  { C := 3380195, D := 1824768, P := 2226858524263, Q := 2062515436800, lo := 908237, hi := 1816471, k := 8287736153515, N0 := 56659043838244253019029530645442214485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (48725872127, 1), (288739288967015284271, 1)], hprime := hprime_13806, heq := rfl },
  { C := 3380195, D := 1824768, P := 2226678560749, Q := 2062348753920, lo := 908536, hi := 1817070, k := 8284335215065, N0 := 56649886389408924464207454743866666535, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (1912985077, 1), (29951345581701360193537, 1)], hprime := hprime_13807, heq := rfl },
  { C := 3380195, D := 1824768, P := 2226618572911, Q := 2062293192960, lo := 908636, hi := 1817270, k := 8283201568915, N0 := 56646834070928383213093175082193682285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (2161, 1), (83616167338820602089526383563, 1)], hprime := hprime_13808, heq := rfl },
  { C := 3380195, D := 1824768, P := 2226338629667, Q := 2062033908480, lo := 909103, hi := 1818202, k := 8277911220215, N0 := 56632591005312725363004855051242622985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (159671, 1), (14707983028156988197558893509, 1)], hprime := hprime_13809, heq := rfl },
  { C := 3380195, D := 1824768, P := 2226138670207, Q := 2061848705280, lo := 909436, hi := 1818869, k := 8274132399715, N0 := 56622418483446282013054359288149379485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (40829, 1), (429932109793, 1), (133761929223427387, 1)], hprime := hprime_13810, heq := rfl },
  { C := 3380195, D := 1824768, P := 2226018694531, Q := 2061737583360, lo := 909636, hi := 1819270, k := 8271865107415, N0 := 56616315408898598048843383533899295785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (859, 1), (1123, 1), (78509049939434747157102077, 1)], hprime := hprime_13811, heq := rfl },
  { C := 3380195, D := 1824768, P := 2225978702639, Q := 2061700542720, lo := 909703, hi := 1819403, k := 8271109343315, N0 := 56614281123811400401732945233083578285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (9950869699250131, 1), (12417211843367431, 1)], hprime := hprime_13812, heq := rfl },
  { C := 3380195, D := 1824768, P := 1824160167769, Q := 1689534712320, lo := 9100200, hi := 18200396, k := 677569548565, N0 := 38019770787693218102822177060074893035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (765527896097, 1), (30738764250780681091, 1)], hprime := hprime_13813, heq := rfl },
  { C := 3380195, D := 1824768, P := 2225738751287, Q := 2061478298880, lo := 910104, hi := 1820205, k := 8266574758715, N0 := 56602076180789533099149128409499532485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6829, 1), (343706687711691996540768438691, 1)], hprime := hprime_13814, heq := rfl },
  { C := 3380195, D := 1824768, P := 2225678763449, Q := 2061422737920, lo := 910204, hi := 1820406, k := 8265441112565, N0 := 56599025150614776607452856252168769035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (1361, 1), (2260159152084037597559390363, 1)], hprime := hprime_13815, heq := rfl },
  { C := 3380195, D := 1824768, P := 2225558787773, Q := 2061311616000, lo := 910405, hi := 1820807, k := 8263173820265, N0 := 56592923336962116024799930395785539735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1123, 1), (3061, 1), (75244991, 1), (9073068328428254093, 1)], hprime := hprime_13816, heq := rfl },
  { C := 3380195, D := 1824768, P := 2225418816151, Q := 2061181973760, lo := 910639, hi := 1821276, k := 8260528645915, N0 := 56585804970097226242580873928214829285, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (401029, 1), (110399875394671638965752207, 1)], hprime := hprime_13817, heq := rfl },
  { C := 3380195, D := 1824768, P := 2225118876961, Q := 2060904168960, lo := 911142, hi := 1822281, k := 8254860415165, N0 := 56570552834407195348694849853851316035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (5206987724069, 1), (64360374548324862523, 1)], hprime := hprime_13818, heq := rfl },
  { C := 3380195, D := 1824768, P := 2225078885069, Q := 2060867128320, lo := 911209, hi := 1822415, k := 8254104651065, N0 := 56568519371642839037383139747296590535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (6033389897, 1), (13406893384344266815993, 1)], hprime := hprime_13819, heq := rfl },
  { C := 3380195, D := 1824768, P := 2224878925609, Q := 2060681925120, lo := 911544, hi := 1823085, k := 8250325830565, N0 := 56558352606036285038023741344030291035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (75656769118452957318793337494439, 1)], hprime := hprime_13820, heq := rfl },
  { C := 3380195, D := 1824768, P := 2224818937771, Q := 2060626364160, lo := 911645, hi := 1823287, k := 8249192184415, N0 := 56555302754524267794305646265140282785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2345233371533247679631169241764059, 1)], hprime := hprime_13821, heq := rfl },
  { C := 3380195, D := 1824768, P := 2224658970203, Q := 2060478201600, lo := 911914, hi := 1823824, k := 8246169128015, N0 := 56547170219183388686336770949738967985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (26347147548699647842075434866051, 1)], hprime := hprime_13822, heq := rfl },
  { C := 3380195, D := 1824768, P := 2224538994527, Q := 2060367079680, lo := 912115, hi := 1824227, k := 8243901835715, N0 := 56541071201428388645399520953843111485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (478555291, 1), (53016598771, 1), (7108687596523, 1)], hprime := hprime_13823, heq := rfl },
  { C := 3380195, D := 1824768, P := 2224479006689, Q := 2060311518720, lo := 912216, hi := 1824429, k := 8242768189565, N0 := 56538021815899314825300705185034332035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (170833679, 1), (13723972813100656444006271, 1)], hprime := hprime_13824, heq := rfl },
  { C := 3380195, D := 1824768, P := 1824060188039, Q := 1689442110720, lo := 9125146, hi := 18250290, k := 675680138315, N0 := 38015603266954478848976004216621583285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (691, 1), (74713, 1), (963659, 1), (1092644837277381643, 1)], hprime := hprime_13825, heq := rfl },
  { C := 3380195, D := 1824768, P := 2224159071553, Q := 2060015193600, lo := 912754, hi := 1825506, k := 8236722076765, N0 := 56521759815222830929678206479472739235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2381651, 1), (2617409, 1), (12128776747260129941, 1)], hprime := hprime_13826, heq := rfl },
  { C := 3380195, D := 1824768, P := 2223919120201, Q := 2059792949760, lo := 913159, hi := 1826314, k := 8232187492165, N0 := 56509564849718105168118958412922063035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (3919, 1), (257513899, 1), (80068328236627464841, 1)], hprime := hprime_13827, heq := rfl },
  { C := 3380195, D := 1824768, P := 2223739156687, Q := 2059626266880, lo := 913462, hi := 1826921, k := 8228786553715, N0 := 56500419489028544249538186966983097485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (147067027, 1), (15931222123269731109041957, 1)], hprime := hprime_13828, heq := rfl },
  { C := 3380195, D := 1824768, P := 2223579189119, Q := 2059478104320, lo := 913732, hi := 1827461, k := 8225763497315, N0 := 56492290900837303553403206984034544285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (456752783, 1), (732694072879493650492439, 1)], hprime := hprime_13829, heq := rfl },
  { C := 3380195, D := 1824768, P := 2223439217497, Q := 2059348462080, lo := 913968, hi := 1827934, k := 8223118322965, N0 := 56485178865858292056834357612273472235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (113, 1), (35677356350852526509765743013, 1)], hprime := hprime_13830, heq := rfl },
  { C := 3380195, D := 1824768, P := 2223339237767, Q := 2059255860480, lo := 914137, hi := 1828272, k := 8221228912715, N0 := 56480099114980897623599041268626370485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (197, 1), (22381217, 1), (18317249535616596931559, 1)], hprime := hprime_13831, heq := rfl },
  { C := 3380195, D := 1824768, P := 2223219262091, Q := 2059144738560, lo := 914340, hi := 1828677, k := 8218961620415, N0 := 56474003715446399460176195327478878785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (29682721, 1), (80904515357, 1), (975180124415447, 1)], hprime := hprime_13832, heq := rfl },
  { C := 3380195, D := 1824768, P := 2223159274253, Q := 2059089177600, lo := 914442, hi := 1828880, k := 8217827974265, N0 := 56470956139027576578834581586044281735, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (61, 1), (322597560125352060425405013671, 1)], hprime := hprime_13833, heq := rfl },
  { C := 3380195, D := 1824768, P := 2223039298577, Q := 2058978055680, lo := 914645, hi := 1829286, k := 8215560681965, N0 := 56464861232886783216890972561453385235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (65357, 1), (720370072627, 1), (49732836268510151, 1)], hprime := hprime_13834, heq := rfl },
  { C := 3380195, D := 1824768, P := 2223019302631, Q := 2058959535360, lo := 914678, hi := 1829354, k := 8215182799915, N0 := 56463845447175872597403654931576163285, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (31, 1), (53, 1), (107, 1), (3555829, 1), (977914327414604871821, 1)], hprime := hprime_13835, heq := rfl },
  { C := 3380195, D := 1824768, P := 2222919322901, Q := 2058866933760, lo := 914848, hi := 1829693, k := 8213293389665, N0 := 56458766655675126389266854814566885535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1448878566441107, 1), (52125524595283577, 1)], hprime := hprime_13836, heq := rfl },
  { C := 3380195, D := 1824768, P := 2222839339117, Q := 2058792852480, lo := 914983, hi := 1829963, k := 8211781861465, N0 := 56454703786939097689917160359811661735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (483317, 1), (495434729, 1), (9776746378457275073, 1)], hprime := hprime_13837, heq := rfl },
  { C := 3380195, D := 1824768, P := 2222779351279, Q := 2058737291520, lo := 915085, hi := 1830167, k := 8210648215315, N0 := 56451656731324740987914741141409026285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10303, 1), (2337311, 1), (122402771759, 1), (794178216497, 1)], hprime := hprime_13838, heq := rfl },
  { C := 3380195, D := 1824768, P := 2222719363441, Q := 2058681730560, lo := 915187, hi := 1830370, k := 8209514569165, N0 := 56448609757942668419492194742432490035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (67, 1), (89, 1), (599, 1), (3709, 1), (13591712101274396237021, 1)], hprime := hprime_13839, heq := rfl },
  { C := 3380195, D := 1824768, P := 2222659375603, Q := 2058626169600, lo := 915288, hi := 1830573, k := 8208380923015, N0 := 56445562866792879984649521162882052985, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (1373, 1), (287087, 1), (950689, 1), (145261844057656307, 1)], hprime := hprime_13840, heq := rfl },
  { C := 3380195, D := 1824768, P := 1823940212363, Q := 1689330988800, lo := 9155267, hi := 18310532, k := 673412846015, N0 := 38010602543586366900820130475706641985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67939, 1), (327917, 1), (70751296979528121192653, 1)], hprime := hprime_13841, heq := rfl },
  { C := 3380195, D := 1824768, P := 2222479412089, Q := 2058459486720, lo := 915593, hi := 1831184, k := 8204979984565, N0 := 56436422686737219481600737340787337035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (8028659957, 1), (17146687209680501145461, 1)], hprime := hprime_13842, heq := rfl },
  { C := 3380195, D := 1824768, P := 2222439420197, Q := 2058422446080, lo := 915661, hi := 1831320, k := 8204224220465, N0 := 56434391636119864421965296604064854735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (80697221840920108992064313389241, 1)], hprime := hprime_13843, heq := rfl },
  { C := 3380195, D := 1824768, P := 2222239460737, Q := 2058237242880, lo := 916001, hi := 1831999, k := 8200445399965, N0 := 56424236931248316680987245049959771235, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (16914253, 1), (211794325181, 1), (12323538233141, 1)], hprime := hprime_13844, heq := rfl },
  { C := 3380195, D := 1824768, P := 2222019505331, Q := 2058033519360, lo := 916375, hi := 1832746, k := 8196288697415, N0 := 56413067811203927213519756189745785785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (22054706746129, 1), (106069656906716945971, 1)], hprime := hprime_13845, heq := rfl },
  { C := 3380195, D := 1824768, P := 2221539602627, Q := 2057589031680, lo := 917192, hi := 1834380, k := 8187219528215, N0 := 56388702659522761275802936310375658985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7247, 1), (1518313, 1), (212512883814423980313749, 1)], hprime := hprime_13846, heq := rfl },
  { C := 3380195, D := 1824768, P := 2221519606681, Q := 2057570511360, lo := 917226, hi := 1834448, k := 8186841646165, N0 := 56387687559080885102814558842382597035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (9098376304700948213096061082537, 1)], hprime := hprime_13847, heq := rfl },
  { C := 3380195, D := 1824768, P := 2221479614789, Q := 2057533470720, lo := 917294, hi := 1834585, k := 8186085882065, N0 := 56385657385607894134697761512871839535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (337234921, 1), (309584950183, 1), (3199417837309, 1)], hprime := hprime_13848, heq := rfl },
  { C := 3380195, D := 1824768, P := 1823860228579, Q := 1689256907520, lo := 9175461, hi := 18350919, k := 671901317815, N0 := 38007268910746034787782598691599123785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1576084134801826033082421674957459, 1)], hprime := hprime_13849, heq := rfl },
  { C := 3380195, D := 1824768, P := 2221179675599, Q := 2057255665920, lo := 917806, hi := 1835608, k := 8180417651315, N0 := 56370432249517820432869979816744230285, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (113, 1), (390310096463170387211511794131, 1)], hprime := hprime_13850, heq := rfl },
  { C := 3380195, D := 1824768, P := 2221159679653, Q := 2057237145600, lo := 917840, hi := 1835676, k := 8180039769265, N0 := 56369417313540512527041347987603366735, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (281, 1), (20641673925870314773178605423, 1)], hprime := hprime_13851, heq := rfl },
  { C := 3380195, D := 1824768, P := 2221059699923, Q := 2057144544000, lo := 918010, hi := 1836018, k := 8178150359015, N0 := 56364342770707779887197976874275880985, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (1493, 1), (1871, 1), (5209, 1), (8837, 1), (83213783, 1), (1006628851, 1)], hprime := hprime_13852, heq := rfl },
  { C := 3380195, D := 1824768, P := 2221039703977, Q := 2057126023680, lo := 918045, hi := 1836086, k := 8177772476965, N0 := 56363327889551994737089260258085750235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (151, 1), (19213, 1), (1827181, 1), (61130411, 1), (379616205607, 1)], hprime := hprime_13853, heq := rfl },
  { C := 3380195, D := 1824768, P := 191084325833, Q := 176982220800, lo := 918245, hi := 1836488, k := 703410471365, N0 := 417190213207816390830782474800856635, pe := [(5, 1), (7, 1), (43, 1), (31727, 1), (957169, 1), (9128091372067705891429, 1)], hprime := hprime_13854, heq := rfl },
  { C := 3380195, D := 1824768, P := 2220919728301, Q := 2057014901760, lo := 918250, hi := 1836496, k := 8175505184665, N0 := 56357238794492613481456663806272530535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (12256477, 1), (345610453, 1), (78815543862720827, 1)], hprime := hprime_13855, heq := rfl },
  { C := 3380195, D := 1824768, P := 2220819748571, Q := 2056922300160, lo := 918420, hi := 1836838, k := 8173615774415, N0 := 56352164799875108398812444822452372785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1901, 1), (102769, 1), (212125323763, 1), (56387984597597, 1)], hprime := hprime_13856, heq := rfl },
  { C := 3380195, D := 1824768, P := 133949614459, Q := 124064075520, lo := 918652, hi := 1837301, k := 492870719215, N0 := 205006163661832339049560509447514385, pe := [(5, 1), (7, 1), (23, 1), (221818958828329, 1), (1148080593115726133, 1)], hprime := hprime_13857, heq := rfl },
  { C := 3380195, D := 1824768, P := 2220679776949, Q := 2056792657920, lo := 918660, hi := 1837317, k := 8170970600065, N0 := 56345061591161260573149944735759281535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3754321, 1), (158097089, 1), (3936527734245521461, 1)], hprime := hprime_13858, heq := rfl },
  { C := 3380195, D := 1824768, P := 2220639785057, Q := 2056755617280, lo := 918728, hi := 1837454, k := 8170214835965, N0 := 56343032185189588185111960387558783235, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (191, 1), (134424425682185648786826896669, 1)], hprime := hprime_13859, heq := rfl },
  { C := 3380195, D := 1824768, P := 2220619789111, Q := 2056737096960, lo := 918763, hi := 1837522, k := 8169836953915, N0 := 56342017495909132680022947016696217285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (347, 1), (6733109123001412262689758908197, 1)], hprime := hprime_13860, heq := rfl },
  { C := 3380195, D := 1824768, P := 1823800240741, Q := 1689201346560, lo := 9190666, hi := 18381328, k := 670767671665, N0 := 38004768782053450525514301476182267535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (23831, 1), (2280397540077782857760161391, 1)], hprime := hprime_13861, heq := rfl },
  { C := 3380195, D := 1824768, P := 2220279858029, Q := 2056422251520, lo := 919345, hi := 1838687, k := 8163412959065, N0 := 56324769176090219364367557642276282535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (122930190154828768651019910390511, 1)], hprime := hprime_13862, heq := rfl },
  { C := 3380195, D := 1824768, P := 2220219870191, Q := 2056366690560, lo := 919448, hi := 1838892, k := 8162279312915, N0 := 56321725629053319028439712052720546285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (3583, 1), (4561408566679, 1), (20414787529607041, 1)], hprime := hprime_13863, heq := rfl },
  { C := 3380195, D := 1824768, P := 2220139886407, Q := 2056292609280, lo := 919585, hi := 1839167, k := 8160767784715, N0 := 56317667694254338343882386763531274485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (937, 1), (148403, 1), (73339786444560208994881, 1)], hprime := hprime_13864, heq := rfl },
  { C := 3380195, D := 1824768, P := 2219979918839, Q := 2056144446720, lo := 919859, hi := 1839716, k := 8157744728315, N0 := 56309552263228559020527057888758593285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (43237, 1), (7925851, 1), (10887132077, 1), (27211471267, 1)], hprime := hprime_13865, heq := rfl },
  { C := 3380195, D := 1824768, P := 2219959922893, Q := 2056125926400, lo := 919894, hi := 1839784, k := 8157366846265, N0 := 56308537875466478671897578189125057735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (301281941, 1), (22206926576002382199421, 1)], hprime := hprime_13866, heq := rfl },
  { C := 3380195, D := 1824768, P := 2219839947217, Q := 2056014804480, lo := 920100, hi := 1840196, k := 8155099553965, N0 := 56302451740769326225140403236651409235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (12223812326139978533302012333279, 1)], hprime := hprime_13867, heq := rfl },
  { C := 3380195, D := 1824768, P := 2219779959379, Q := 2055959243520, lo := 920203, hi := 1840402, k := 8153965907815, N0 := 56299408796769176202131624989553733785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (3823, 1), (19609, 1), (114883, 1), (883004018526793277, 1)], hprime := hprime_13868, heq := rfl },
  { C := 3380195, D := 1824768, P := 2219659983703, Q := 2055848121600, lo := 920409, hi := 1840815, k := 8151698615515, N0 := 56293323155465728556853686953636680485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (7727, 1), (171022143767, 1), (252352913117303753, 1)], hprime := hprime_13869, heq := rfl },
  { C := 3380195, D := 1824768, P := 2219619991811, Q := 2055811080960, lo := 920478, hi := 1840952, k := 8150942851415, N0 := 56291294681459943016054261225598639785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (396187389888623, 1), (5891872263761083133, 1)], hprime := hprime_13870, heq := rfl },
  { C := 3380195, D := 1824768, P := 2219540008027, Q := 2055736999680, lo := 920615, hi := 1841227, k := 8149431323215, N0 := 56287237843091417445895240195424023985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (797, 1), (1321, 1), (661373, 1), (115589150733368677591, 1)], hprime := hprime_13871, heq := rfl },
  { C := 3380195, D := 1824768, P := 2219440028297, Q := 2055644398080, lo := 920787, hi := 1841571, k := 8147541912965, N0 := 56282167000711470817146145956271002235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (71248901954557, 1), (32757094121539644877, 1)], hprime := hprime_13872, heq := rfl },
  { C := 3380195, D := 1824768, P := 2219420032351, Q := 2055625877760, lo := 920822, hi := 1841640, k := 8147164030915, N0 := 56281152859646242869256284714915764285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (337, 1), (123291862607, 1), (3304170753403243553, 1)], hprime := hprime_13873, heq := rfl },
  { C := 3380195, D := 1824768, P := 2219120093161, Q := 2055348072960, lo := 921338, hi := 1842673, k := 8141495800165, N0 := 56265941840098278765306670353601851035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (971, 1), (12063933849967, 1), (462139275818027, 1)], hprime := hprime_13874, heq := rfl },
  { C := 3380195, D := 1824768, P := 2219080101269, Q := 2055311032320, lo := 921407, hi := 1842811, k := 8140740036065, N0 := 56263913859486198025986481542120405535, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (198941, 1), (104934769, 1), (505715997558449101, 1)], hprime := hprime_13875, heq := rfl },
  { C := 3380195, D := 1824768, P := 2219060105323, Q := 2055292512000, lo := 921442, hi := 1842880, k := 8140362154015, N0 := 56262899882885538345256365939617365985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 2), (557, 1), (3436180315552704212425413133, 1)], hprime := hprime_13876, heq := rfl },
  { C := 3380195, D := 1824768, P := 2218960125593, Q := 2055199910400, lo := 921614, hi := 1843225, k := 8138472743765, N0 := 56257830136936046830905575959479000235, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (5457637, 1), (2105692871443086482999999, 1)], hprime := hprime_13877, heq := rfl },
  { C := 3380195, D := 1824768, P := 2218640190457, Q := 2054903585280, lo := 922166, hi := 1844329, k := 8132426630965, N0 := 56241608484900311145140673985656748235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (509408063, 1), (4578304266509533745278903, 1)], hprime := hprime_13878, heq := rfl },
  { C := 3380195, D := 1824768, P := 191065810807, Q := 176965071360, lo := 922221, hi := 1844439, k := 700310121595, N0 := 417109368266804666156979491996668805, pe := [(5, 1), (7, 1), (17, 1), (193, 1), (3632249473303475997361253032583, 1)], hprime := hprime_13879, heq := rfl },
  { C := 3380195, D := 1824768, P := 2218460226943, Q := 2054736902400, lo := 922477, hi := 1844951, k := 8129025692515, N0 := 56232484833533761491646326868207971485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (28094539385091897255193526434933, 1)], hprime := hprime_13880, heq := rfl },
  { C := 3380195, D := 1824768, P := 2218280263429, Q := 2054570219520, lo := 922788, hi := 1845574, k := 8125624754065, N0 := 56223361922257769040370835125594087535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (151, 1), (691, 1), (20312612581, 1), (18033454554739889, 1)], hprime := hprime_13881, heq := rfl },
  { C := 3380195, D := 1824768, P := 2218040312077, Q := 2054347975680, lo := 923204, hi := 1846405, k := 8121090169465, N0 := 56211199191808423642121732274074297735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (67, 1), (367, 1), (1412555153617, 1), (5162332232251781, 1)], hprime := hprime_13882, heq := rfl },
  { C := 3380195, D := 1824768, P := 2217860348563, Q := 2054181292800, lo := 923516, hi := 1847028, k := 8117689231015, N0 := 56202078007410397996023569739408496985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2330585859730889404769793478723139, 1)], hprime := hprime_13883, heq := rfl },
  { C := 3380195, D := 1824768, P := 2217820356671, Q := 2054144252160, lo := 923585, hi := 1847167, k := 8116933466915, N0 := 56200051178050295126821600399892440285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2330501811239904421597412415504559, 1)], hprime := hprime_13884, heq := rfl },
  { C := 3380195, D := 1824768, P := 2217680385049, Q := 2054014609920, lo := 923828, hi := 1847652, k := 8114288292565, N0 := 56192957563102929552144262579577589035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (61, 1), (113, 1), (4222747, 1), (3480674790379221374273, 1)], hprime := hprime_13885, heq := rfl },
  { C := 3380195, D := 1824768, P := 2217620397211, Q := 2053959048960, lo := 923932, hi := 1847861, k := 8113154646415, N0 := 56189917579465008338010905831819484785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (7491841661081, 1), (16369255890028076881, 1)], hprime := hprime_13886, heq := rfl },
  { C := 3380195, D := 1824768, P := 2217520417481, Q := 2053866447360, lo := 924105, hi := 1848208, k := 8111265236165, N0 := 56184851122806882166855028628725087035, pe := [(5, 1), (7, 1), (13, 3), (53, 1), (449, 1), (30704280331913511677932776689, 1)], hprime := hprime_13887, heq := rfl },
  { C := 3380195, D := 1824768, P := 2217280466129, Q := 2053644203520, lo := 924522, hi := 1849041, k := 8106730651565, N0 := 56172692558793266203319481961460990035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2749, 1), (15361, 1), (575506562941, 1), (13692899663263, 1)], hprime := hprime_13888, heq := rfl },
  { C := 3380195, D := 1824768, P := 2217020518831, Q := 2053403439360, lo := 924974, hi := 1849946, k := 8101818184915, N0 := 56159522265861423543570343422673898285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (96443, 1), (46368793, 1), (520762419392051031541, 1)], hprime := hprime_13889, heq := rfl },
  { C := 3380195, D := 1824768, P := 2216920539101, Q := 2053310837760, lo := 925148, hi := 1850294, k := 8099928774665, N0 := 56154457179741366265412346543347820535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4421, 1), (1913051568809, 1), (275327616519662881, 1)], hprime := hprime_13890, heq := rfl },
  { C := 3380195, D := 1824768, P := 2216840555317, Q := 2053236756480, lo := 925288, hi := 1850572, k := 8098417246465, N0 := 56150405275309888710045694678739156735, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (167, 1), (18614443, 1), (7845305719, 1), (2328656249111, 1)], hprime := hprime_13891, heq := rfl },
  { C := 3380195, D := 1824768, P := 2216780567479, Q := 2053181195520, lo := 925392, hi := 1850781, k := 8097283600315, N0 := 56147366442923945366030557402946441285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (34259, 1), (272467301, 1), (249432507573367663001, 1)], hprime := hprime_13892, heq := rfl },
  { C := 3380195, D := 1824768, P := 2216740575587, Q := 2053144154880, lo := 925462, hi := 1850921, k := 8096527836215, N0 := 56145340600351252099787061896543574985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (10468019, 1), (107091806483, 1), (159757904521639, 1)], hprime := hprime_13893, heq := rfl },
  { C := 3380195, D := 1824768, P := 2216720579641, Q := 2053125634560, lo := 925497, hi := 1850990, k := 8096149954165, N0 := 56144327692770286155595292946579825035, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (1230340450883689, 1), (8720343304875593, 1)], hprime := hprime_13894, heq := rfl },
  { C := 3380195, D := 1824768, P := 2216680587749, Q := 2053088593920, lo := 925566, hi := 1851130, k := 8095394190065, N0 := 56142301905019115645071712653127691535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (30529, 1), (2828383, 1), (46820309, 1), (575861277423743, 1)], hprime := hprime_13895, heq := rfl },
  { C := 3380195, D := 1824768, P := 2216620599911, Q := 2053033032960, lo := 925671, hi := 1851339, k := 8094260543915, N0 := 56139263291919263323936236229137907285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (571, 1), (21649, 1), (613432976442134587953703, 1)], hprime := hprime_13896, heq := rfl },
  { C := 3380195, D := 1824768, P := 1791766735249, Q := 1659531793920, lo := 92606467, hi := 185212931, k := 65400627565, N0 := 36681446530840515691176479364721254035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (43271, 1), (5021855539786835155630592497, 1)], hprime := hprime_13897, heq := rfl },
  { C := 3380195, D := 1824768, P := 2216320660721, Q := 2052755228160, lo := 926194, hi := 1852386, k := 8088592313165, N0 := 56124071459904263721956946400580474035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (25077969850091, 1), (92804605029181560899, 1)], hprime := hprime_13898, heq := rfl },
  { C := 3380195, D := 1824768, P := 1823520297497, Q := 1688942062080, lo := 9262307, hi := 18524611, k := 665477322965, N0 := 37993102602114925290040566194426472235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (44870123161, 1), (45249906001, 1), (775965747649, 1)], hprime := hprime_13899, heq := rfl },
  { C := 3380195, D := 1824768, P := 2216260672883, Q := 2052699667200, lo := 926299, hi := 1852595, k := 8087458667015, N0 := 56121033340198116202300706893147284985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (13935479654052405130183516084517, 1)], hprime := hprime_13900, heq := rfl },
  { C := 3380195, D := 1824768, P := 2216140697207, Q := 2052588545280, lo := 926509, hi := 1853014, k := 8085191374715, N0 := 56114957347482673563727846336559204485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (569, 1), (15797, 1), (652099668734963055790159, 1)], hprime := hprime_13901, heq := rfl },
  { C := 3380195, D := 1824768, P := 2216120701261, Q := 2052570024960, lo := 926544, hi := 1853084, k := 8084813492665, N0 := 56113944714009321398135653451349118535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3174793, 1), (732939486548255101923946613, 1)], hprime := hprime_13902, heq := rfl },
  { C := 3380195, D := 1824768, P := 2216080709369, Q := 2052532984320, lo := 926614, hi := 1853224, k := 8084057728565, N0 := 56111919474473378444811225287404313035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2521, 1), (76157, 1), (176672579, 1), (68598723881059543, 1)], hprime := hprime_13903, heq := rfl },
  { C := 3380195, D := 1824768, P := 1823500301551, Q := 1688923541760, lo := 9267468, hi := 18534932, k := 665099440915, N0 := 37992269372074791217870907690489474285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (2081, 1), (6699732235787964429881681903, 1)], hprime := hprime_13904, heq := rfl },
  { C := 3380195, D := 1824768, P := 2215780770179, Q := 2052255179520, lo := 927138, hi := 1854273, k := 8078389497815, N0 := 56096731342911164853926212333021343785, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (56596381, 1), (159782476727, 1), (5982242643899, 1)], hprime := hprime_13905, heq := rfl },
  { C := 3380195, D := 1824768, P := 2215760774233, Q := 2052236659200, lo := 927173, hi := 1854343, k := 8078011615765, N0 := 56095718873902380955493765086663456235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (26136801829204342001455462746001, 1)], hprime := hprime_13906, heq := rfl },
  { C := 3380195, D := 1824768, P := 2215580810719, Q := 2052069976320, lo := 927488, hi := 1854974, k := 8074610677315, N0 := 56086607063984746537501103966572964285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (83, 1), (431, 1), (160923622351, 1), (13032719430791243, 1)], hprime := hprime_13907, heq := rfl },
  { C := 3380195, D := 1824768, P := 2215420843151, Q := 2051921813760, lo := 927769, hi := 1855534, k := 8071587620915, N0 := 56078508298701884952999999828823054285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (1516199, 1), (112457479, 1), (120694142526051583, 1)], hprime := hprime_13908, heq := rfl },
  { C := 3380195, D := 1824768, P := 2215360855313, Q := 2051866252800, lo := 927874, hi := 1855745, k := 8070453974765, N0 := 56075471412479999437041852612781353235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (241, 1), (144010388416263849357596059387, 1)], hprime := hprime_13909, heq := rfl },
  { C := 3380195, D := 1824768, P := 2215220883691, Q := 2051736610560, lo := 928119, hi := 1856236, k := 8067808800415, N0 := 56068385664421149308172347850896658785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (499, 1), (133866749356541, 1), (1200216310839569, 1)], hprime := hprime_13910, heq := rfl },
  { C := 3380195, D := 1824768, P := 2215040920177, Q := 2051569927680, lo := 928435, hi := 1856868, k := 8064407861965, N0 := 56059276074775186496836252855310845235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2243, 1), (2417, 1), (260441, 1), (1319443, 1), (178260970773559, 1)], hprime := hprime_13911, heq := rfl },
  { C := 3380195, D := 1824768, P := 2214940940447, Q := 2051477326080, lo := 928611, hi := 1857219, k := 8062518451715, N0 := 56054215511430756565571261044420223485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (31477, 1), (457669747243, 1), (161352416063730649, 1)], hprime := hprime_13912, heq := rfl },
  { C := 3380195, D := 1824768, P := 2214920944501, Q := 2051458805760, lo := 928646, hi := 1857290, k := 8062140569665, N0 := 56053203426172631957178220288717465535, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (43, 1), (53, 1), (92791, 1), (1948353123955222745954107, 1)], hprime := hprime_13913, heq := rfl },
  { C := 3380195, D := 1824768, P := 2214641001257, Q := 2051199521280, lo := 929139, hi := 1858274, k := 8056850220965, N0 := 56039035191935535664774165935516678235, pe := [(5, 1), (7, 1), (13, 1), (29, 2), (53, 1), (983, 1), (1453, 1), (1664227, 1), (72374273, 1), (16061698801, 1)], hprime := hprime_13914, heq := rfl },
  { C := 3380195, D := 1824768, P := 2214521025581, Q := 2051088399360, lo := 929350, hi := 1858697, k := 8054582928665, N0 := 56032963639763436239514437627937954535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2323573030883824849243808319632509, 1)], hprime := hprime_13915, heq := rfl },
  { C := 3380195, D := 1824768, P := 2214441041797, Q := 2051014318080, lo := 929491, hi := 1858978, k := 8053071400465, N0 := 56028916121053779141741002799387914735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (367, 1), (2856125179, 1), (2216571029494219199873, 1)], hprime := hprime_13916, heq := rfl },
  { C := 3380195, D := 1824768, P := 2214321066121, Q := 2050903196160, lo := 929702, hi := 1859401, k := 8050804108165, N0 := 56022845117096907273680426621316519035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (278269, 1), (16934257051691541896250977, 1)], hprime := hprime_13917, heq := rfl },
  { C := 3380195, D := 1824768, P := 2214261078283, Q := 2050847635200, lo := 929808, hi := 1859613, k := 8049670462015, N0 := 56019809738466897540019947761419969985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (14796353919440393111040369926327, 1)], hprime := hprime_13918, heq := rfl },
  { C := 3380195, D := 1824768, P := 2214161098553, Q := 2050755033600, lo := 929984, hi := 1859965, k := 8047781051765, N0 := 56014750956821957169652200371428164235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (911, 1), (844499, 1), (3019239930478655331102301, 1)], hprime := hprime_13919, heq := rfl },
  { C := 3380195, D := 1824768, P := 2214081114769, Q := 2050680952320, lo := 930125, hi := 1860247, k := 8046269523565, N0 := 56010704095970573140517748098286918035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1338217, 1), (1205125979, 1), (1440206526141557563, 1)], hprime := hprime_13920, heq := rfl },
  { C := 3380195, D := 1824768, P := 2214021126931, Q := 2050625391360, lo := 930231, hi := 1860459, k := 8045135877415, N0 := 56007669046269699941176760516094765785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (67, 1), (568271131769253039782783351957, 1)], hprime := hprime_13921, heq := rfl },
  { C := 3380195, D := 1824768, P := 2213681195849, Q := 2050310545920, lo := 930831, hi := 1861660, k := 8038711882565, N0 := 55990471984574563223642095250609999035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (347, 1), (47111, 1), (142028357479079393113304077, 1)], hprime := hprime_13922, heq := rfl },
  { C := 3380195, D := 1824768, P := 2213661199903, Q := 2050292025600, lo := 930867, hi := 1861731, k := 8038334000515, N0 := 55989460474942427550308164230889935485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (125453, 1), (18507082677371583172442711563, 1)], hprime := hprime_13923, heq := rfl },
  { C := 3380195, D := 1824768, P := 2213561220173, Q := 2050199424000, lo := 931044, hi := 1862084, k := 8036444590265, N0 := 55984403063835556072938297164666449735, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (569, 1), (10424317, 1), (9546321422122099126273, 1)], hprime := hprime_13924, heq := rfl },
  { C := 3380195, D := 1824768, P := 2213541224227, Q := 2050180903680, lo := 931079, hi := 1862155, k := 8036066708215, N0 := 55983391609024943155324281357897118985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (142469, 1), (2674865737147, 1), (264863271783251, 1)], hprime := hprime_13925, heq := rfl },
  { C := 3380195, D := 1824768, P := 2213481236389, Q := 2050125342720, lo := 931185, hi := 1862367, k := 8034933062065, N0 := 55980357299414627158202149150539859535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (83, 1), (1487, 1), (3855904228213, 1), (168203528701177, 1)], hprime := hprime_13926, heq := rfl },
  { C := 3380195, D := 1824768, P := 2212821370171, Q := 2049514172160, lo := 932355, hi := 1864706, k := 8022462954415, N0 := 55946985321031904006130300951732552785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (7039, 1), (1451953142677235883777614503, 1)], hprime := hprime_13927, heq := rfl },
  { C := 3380195, D := 1824768, P := 2212721390441, Q := 2049421570560, lo := 932532, hi := 1865061, k := 8020573544165, N0 := 55941929828678328978957466338784715035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2319798043901236947085111604345209, 1)], hprime := hprime_13928, heq := rfl },
  { C := 3380195, D := 1824768, P := 2212661402603, Q := 2049366009600, lo := 932639, hi := 1865274, k := 8019439898015, N0 := 55938896642909229474093595996917477985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (4051, 1), (331989349, 1), (246400846649804318323, 1)], hprime := hprime_13929, heq := rfl },
  { C := 3380195, D := 1824768, P := 2212581418819, Q := 2049291928320, lo := 932781, hi := 1865558, k := 8017928369815, N0 := 55934852523133983230954904371312871785, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (947, 1), (32462809469, 1), (200132582305103869, 1)], hprime := hprime_13930, heq := rfl },
  { C := 3380195, D := 1824768, P := 2212361463413, Q := 2049088204800, lo := 933172, hi := 1866340, k := 8013771667265, N0 := 55923731947547993953472336578972780735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1193693, 1), (2961387269, 1), (656025962363540917, 1)], hprime := hprime_13931, heq := rfl },
  { C := 3380195, D := 1824768, P := 187288745503, Q := 173466585600, lo := 9332018, hi := 18664032, k := 67838768515, N0 := 400780809279947720942574176885967485, pe := [(5, 1), (7, 1), (17, 1), (113, 1), (163, 1), (3559, 1), (28524333797, 1), (360230438106599, 1)], hprime := hprime_13932, heq := rfl },
  { C := 3380195, D := 1824768, P := 2212161503953, Q := 2048903001600, lo := 933528, hi := 1867052, k := 8009992846765, N0 := 55913623292755561017223063903483249235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (100809749105744324779314812003143, 1)], hprime := hprime_13933, heq := rfl },
  { C := 3380195, D := 1824768, P := 2212061524223, Q := 2048810400000, lo := 933706, hi := 1867408, k := 8008103436515, N0 := 55908569307993861772347897646680563485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (109, 1), (1636143014088832512066106950967, 1)], hprime := hprime_13934, heq := rfl },
  { C := 3380195, D := 1824768, P := 2211941548547, Q := 2048699278080, lo := 933919, hi := 1867836, k := 8005836144215, N0 := 55902504827798197834957231809746370985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (197, 1), (5347, 1), (9803, 1), (13205646491624224485671, 1)], hprime := hprime_13935, heq := rfl },
  { C := 3380195, D := 1824768, P := 2211881560709, Q := 2048643717120, lo := 934026, hi := 1868050, k := 8004702498065, N0 := 55899472711048792066631708120418423535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1297, 1), (5520164801, 1), (323763901933904995397, 1)], hprime := hprime_13936, heq := rfl },
  { C := 3380195, D := 1824768, P := 2211821572871, Q := 2048588156160, lo := 934133, hi := 1868264, k := 8003568851915, N0 := 55896440676531670431886057250516575285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (227, 1), (6827, 1), (248265769, 1), (10369269272031539, 1)], hprime := hprime_13937, heq := rfl },
  { C := 3380195, D := 1824768, P := 2211741589087, Q := 2048514074880, lo := 934276, hi := 1868549, k := 8002057323715, N0 := 55892398091759061348904991587532487485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (383, 1), (7499, 1), (239539, 1), (116168697425820087157, 1)], hprime := hprime_13938, heq := rfl },
  { C := 3380195, D := 1824768, P := 2211641609357, Q := 2048421473280, lo := 934454, hi := 1868906, k := 8000167913465, N0 := 55887345066374010329128341557367625735, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (4989542155099, 1), (8763743274844807787, 1)], hprime := hprime_13939, heq := rfl },
  { C := 3380195, D := 1824768, P := 2211581621519, Q := 2048365912320, lo := 934561, hi := 1869120, k := 7999034267315, N0 := 55884313360786025228702181965170174285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (54767, 1), (1106364826429, 1), (626982624888233, 1)], hprime := hprime_13940, heq := rfl },
  { C := 3380195, D := 1824768, P := 2211561625573, Q := 2048347392000, lo := 934597, hi := 1869191, k := 7998656385265, N0 := 55883302810530537780466767172087934735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (883, 1), (66246689, 1), (39615935765653683055447, 1)], hprime := hprime_13941, heq := rfl },
  { C := 3380195, D := 1824768, P := 2211521633681, Q := 2048310351360, lo := 934669, hi := 1869334, k := 7997900621165, N0 := 55881281737430324261855895192398822035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (11762858329520944851153345210797, 1)], hprime := hprime_13942, heq := rfl },
  { C := 3380195, D := 1824768, P := 2211281682329, Q := 2048088107520, lo := 935097, hi := 1870192, k := 7993366036565, N0 := 55869156066330361730269476295574405035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (3253, 1), (5480935547, 1), (9995458820598020123, 1)], hprime := hprime_13943, heq := rfl },
  { C := 3380195, D := 1824768, P := 2211261686383, Q := 2048069587200, lo := 935133, hi := 1870263, k := 7992988154515, N0 := 55868145653128681171333849534868997485, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (157329593, 1), (123742706277015266115617, 1)], hprime := hprime_13944, heq := rfl },
  { C := 3380195, D := 1824768, P := 2211141710707, Q := 2047958465280, lo := 935348, hi := 1870692, k := 7990720862215, N0 := 55862083365793927462739792215964116985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (8690477, 1), (2665524217, 1), (3225833304810841, 1)], hprime := hprime_13945, heq := rfl },
  { C := 3380195, D := 1824768, P := 1823160370469, Q := 1688608696320, lo := 9356108, hi := 18712213, k := 658675446065, N0 := 37978105859341342261844551053804195535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9162984792457, 1), (171873558458186145037, 1)], hprime := hprime_13946, heq := rfl },
  { C := 3380195, D := 1824768, P := 2210561828273, Q := 2047421376000, lo := 936387, hi := 1872770, k := 7979762282765, N0 := 55832786947329750959178010270006677235, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (47250451236913049257323970828561, 1)], hprime := hprime_13947, heq := rfl },
  { C := 3380195, D := 1824768, P := 2210481844489, Q := 2047347294720, lo := 936530, hi := 1873057, k := 7978250754565, N0 := 55828746665061097616433383550953367035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (10685843887, 1), (705705352384522216301, 1)], hprime := hprime_13948, heq := rfl },
  { C := 3380195, D := 1824768, P := 2210421856651, Q := 2047291733760, lo := 936638, hi := 1873272, k := 7977117108415, N0 := 55825716549297272431884765134327166785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (89, 1), (109, 1), (11351, 1), (312427, 1), (370247, 1), (25963202744923, 1)], hprime := hprime_13949, heq := rfl },
  { C := 3380195, D := 1824768, P := 2210381864759, Q := 2047254693120, lo := 936710, hi := 1873416, k := 7976361344315, N0 := 55823696517805991271952282200701977285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (42089, 1), (255413, 1), (215337526045241300225587, 1)], hprime := hprime_13950, heq := rfl },
  { C := 3380195, D := 1824768, P := 2210321876921, Q := 2047199132160, lo := 936817, hi := 1873632, k := 7975227698165, N0 := 55820666539095972976703451816452609035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (100642152257923487954824170084383, 1)], hprime := hprime_13951, heq := rfl },
  { C := 3380195, D := 1824768, P := 1791726743357, Q := 1659494753280, lo := 93687039, hi := 187374076, k := 64644863465, N0 := 36679809098756546700532267614260275735, pe := [(5, 1), (7, 1), (13, 3), (19, 1), (53, 1), (24631, 1), (282911, 1), (27102347, 1), (2508191637037, 1)], hprime := hprime_13952, heq := rfl },
  { C := 3380195, D := 1824768, P := 2210261889083, Q := 2047143571200, lo := 936925, hi := 1873847, k := 7974094052015, N0 := 55817636642618238815034494251629339985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (89, 1), (5197, 1), (184211, 1), (936759047720926904057, 1)], hprime := hprime_13953, heq := rfl },
  { C := 3380195, D := 1824768, P := 2210241893137, Q := 2047125050880, lo := 936961, hi := 1873919, k := 7973716169965, N0 := 55816626695399501679718146801005161235, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (372613, 1), (165089003, 1), (170258145503098931, 1)], hprime := hprime_13954, heq := rfl },
  { C := 3380195, D := 1824768, P := 2210141913407, Q := 2047032449280, lo := 937141, hi := 1874278, k := 7971826759715, N0 := 55811577096359622892436197580261099485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1013, 1), (23174941, 1), (14083509983309365006169, 1)], hprime := hprime_13955, heq := rfl },
  { C := 3380195, D := 1824768, P := 2210021937731, Q := 2046921327360, lo := 937356, hi := 1874710, k := 7969559467415, N0 := 55805517879030143504157392186597255785, pe := [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (1301, 1), (480911359, 1), (585999637, 1), (17484088493, 1)], hprime := hprime_13956, heq := rfl },
  { C := 3380195, D := 1824768, P := 2209761990433, Q := 2046680563200, lo := 937824, hi := 1875645, k := 7964647000765, N0 := 55792390703225948218121568633561511235, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (396119, 1), (49631273, 1), (2736769119737308829, 1)], hprime := hprime_13957, heq := rfl },
  { C := 3380195, D := 1824768, P := 2209282087729, Q := 2046236075520, lo := 938689, hi := 1877376, k := 7955577831565, N0 := 55768159973918579305636850909388210035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (19015483, 1), (3923105563202709922906733, 1)], hprime := hprime_13958, heq := rfl },
  { C := 3380195, D := 1824768, P := 1823040394793, Q := 1688497574400, lo := 9387807, hi := 18775611, k := 656408153765, N0 := 37973107602941754321084861895672230235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3659, 1), (430354614608201719057248764171, 1)], hprime := hprime_13959, heq := rfl },
  { C := 3380195, D := 1824768, P := 2208942156647, Q := 2045921230080, lo := 939303, hi := 1878604, k := 7949153836715, N0 := 55750999724875973054025251140320518485, pe := [(5, 1), (7, 1), (13, 2), (23, 2), (53, 1), (83, 1), (4050310114996727268553317329, 1)], hprime := hprime_13960, heq := rfl },
  { C := 3380195, D := 1824768, P := 1823020398847, Q := 1688479054080, lo := 9393111, hi := 18786220, k := 656030271715, N0 := 37972274592187711271794864243538163485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (338263, 1), (4655055361035013901589962153, 1)], hprime := hprime_13961, heq := rfl },
  { C := 3380195, D := 1824768, P := 2208882168809, Q := 2045865669120, lo := 939412, hi := 1878821, k := 7948020190565, N0 := 55747971719740773964693368422297531035, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (19, 1), (53, 1), (157, 1), (1279, 1), (1026043, 1), (4962556721575150661, 1)], hprime := hprime_13962, heq := rfl },
  { C := 3380195, D := 1824768, P := 2208862172863, Q := 2045847148800, lo := 939448, hi := 1878893, k := 7947642308515, N0 := 55746962402969548520156045920606779485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1176709357, 1), (177859204543, 1), (11045576535989, 1)], hprime := hprime_13963, heq := rfl },
  { C := 3380195, D := 1824768, P := 2208742197187, Q := 2045736026880, lo := 939665, hi := 1879327, k := 7945375016215, N0 := 55740906694217525497951814155789834985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2957, 1), (111670226745106196523864588361, 1)], hprime := hprime_13964, heq := rfl },
  { C := 3380195, D := 1824768, P := 2208622221511, Q := 2045624904960, lo := 939882, hi := 1879761, k := 7943107723915, N0 := 55734851314394639010067073668677287285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (261509, 1), (6726539, 1), (1313896864093353006209, 1)], hprime := hprime_13965, heq := rfl },
  { C := 3380195, D := 1824768, P := 2208582229619, Q := 2045587864320, lo := 939955, hi := 1879906, k := 7942351959815, N0 := 55732832927549040521732047123574081785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (74363, 1), (6969481, 1), (3622053319, 1), (1231151994887, 1)], hprime := hprime_13966, heq := rfl },
  { C := 3380195, D := 1824768, P := 2208562233673, Q := 2045569344000, lo := 939991, hi := 1879979, k := 7941974077765, N0 := 55731823747831621966494512654260162235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (821, 1), (2089, 1), (2339, 1), (55426448243, 1), (10394105489653, 1)], hprime := hprime_13967, heq := rfl },
  { C := 3380195, D := 1824768, P := 2208522241781, Q := 2045532303360, lo := 940063, hi := 1880124, k := 7941218313665, N0 := 55729805415807546233879401322107689535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (61, 1), (1568509, 1), (1674076447, 1), (497519521696607, 1)], hprime := hprime_13968, heq := rfl },
  { C := 3380195, D := 1824768, P := 2208442257997, Q := 2045458222080, lo := 940208, hi := 1880413, k := 7939706785465, N0 := 55725768861402440280089009083704209735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (94169, 1), (24539225098073888646033351781, 1)], hprime := hprime_13969, heq := rfl },
  { C := 3380195, D := 1824768, P := 2208342278267, Q := 2045365620480, lo := 940389, hi := 1880776, k := 7937817375215, N0 := 55720723373976768171800700834265107985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1579, 1), (1463347094464545694581226746241, 1)], hprime := hprime_13970, heq := rfl },
  { C := 3380195, D := 1824768, P := 2208322282321, Q := 2045347100160, lo := 940426, hi := 1880848, k := 7937439493165, N0 := 55719714303902395128002996790852654035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (25447, 1), (924743358017, 1), (14027031239804113, 1)], hprime := hprime_13971, heq := rfl },
  { C := 3380195, D := 1824768, P := 2208282290429, Q := 2045310059520, lo := 940498, hi := 1880993, k := 7936683729065, N0 := 55717696191164410418267546310503112535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (359, 1), (58271035897, 1), (486556008704663329, 1)], hprime := hprime_13972, heq := rfl },
  { C := 3380195, D := 1824768, P := 2208162314753, Q := 2045198937600, lo := 940716, hi := 1881429, k := 7934416436765, N0 := 55711642072236547311940855721257419235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (29191, 1), (381018607, 1), (623652083, 1), (25619922143, 1)], hprime := hprime_13973, heq := rfl },
  { C := 3380195, D := 1824768, P := 2208142318807, Q := 2045180417280, lo := 940752, hi := 1881501, k := 7934038554715, N0 := 55710633084394458401723024497271064485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (4007247958714927, 1), (18597001122477047, 1)], hprime := hprime_13974, heq := rfl },
  { C := 3380195, D := 1824768, P := 1822960411009, Q := 1688423493120, lo := 9409062, hi := 18818120, k := 654896625565, N0 := 37969775614747104879644786500086696035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1574529364078254400980501202574609, 1)], hprime := hprime_13975, heq := rfl },
  { C := 3380195, D := 1824768, P := 2207962355293, Q := 2045013734400, lo := 941079, hi := 1882155, k := 7930637616265, N0 := 55701552604977078877661907578524367735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2309830089362516229635575682294189, 1)], hprime := hprime_13976, heq := rfl },
  { C := 3380195, D := 1824768, P := 2207662416103, Q := 2044735929600, lo := 941624, hi := 1883245, k := 7924969385515, N0 := 55686420117260462342490835769135190485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (241, 1), (511731487, 1), (125665650077566676533, 1)], hprime := hprime_13977, heq := rfl },
  { C := 3380195, D := 1824768, P := 2207622424211, Q := 2044698888960, lo := 941697, hi := 1883390, k := 7924213621415, N0 := 55684402607559227945674452631243709785, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (113, 1), (24763, 1), (139483, 1), (120738906375229050683, 1)], hprime := hprime_13978, heq := rfl },
  { C := 3380195, D := 1824768, P := 2207482452589, Q := 2044569246720, lo := 941951, hi := 1883900, k := 7921568447065, N0 := 55677341611417902024346666516614874535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (110569, 1), (234713, 1), (12709330065598829474971, 1)], hprime := hprime_13979, heq := rfl },
  { C := 3380195, D := 1824768, P := 2207442460697, Q := 2044532206080, lo := 942024, hi := 1884046, k := 7920812682965, N0 := 55675324266181235894690029017575592235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (701, 1), (2287, 1), (7177, 1), (108571, 1), (372810359, 1), (4957315399, 1)], hprime := hprime_13980, heq := rfl },
  { C := 3380195, D := 1824768, P := 2207382472859, Q := 2044476645120, lo := 942134, hi := 1884264, k := 7919679036815, N0 := 55672298316853140144854966785205084785, pe := [(5, 1), (7, 1), (13, 3), (53, 1), (1051, 2), (12366868638284804934982411, 1)], hprime := hprime_13981, heq := rfl },
  { C := 3380195, D := 1824768, P := 2207262497183, Q := 2044365523200, lo := 942352, hi := 1884701, k := 7917411744515, N0 := 55666246664893801045924460778742367485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (36991589, 1), (62402456510848360508049251, 1)], hprime := hprime_13982, heq := rfl },
  { C := 3380195, D := 1824768, P := 2207122525561, Q := 2044235880960, lo := 942607, hi := 1885212, k := 7914766570165, N0 := 55659186820004452994714894136078921035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (349, 1), (163576331, 1), (876135017, 1), (3549680872091, 1)], hprime := hprime_13983, heq := rfl },
  { C := 3380195, D := 1824768, P := 2207022545831, Q := 2044143279360, lo := 942790, hi := 1885576, k := 7912877159915, N0 := 55654144347762532451021922598930123285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (54667, 1), (116356965551, 1), (362821166708488427, 1)], hprime := hprime_13984, heq := rfl },
  { C := 3380195, D := 1824768, P := 2206762598533, Q := 2043902515200, lo := 943264, hi := 1886525, k := 7907964693265, N0 := 55641034988953232773958543254882538735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (2013728557899271, 1), (5936762774514563, 1)], hprime := hprime_13985, heq := rfl },
  { C := 3380195, D := 1824768, P := 2206642622857, Q := 2043791393280, lo := 943483, hi := 1886964, k := 7905697400965, N0 := 55634985036461099102345408849892538235, pe := [(5, 1), (7, 3), (13, 1), (23, 1), (53, 1), (67, 1), (599, 1), (2999, 1), (3631, 1), (2208889, 1), (2120599042819, 1)], hprime := hprime_13986, heq := rfl },
  { C := 3380195, D := 1824768, P := 2206542643127, Q := 2043698791680, lo := 943666, hi := 1887329, k := 7903807990715, N0 := 55629943660649633673050741571758396485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (28387, 1), (28834767751, 1), (2818288174418301547, 1)], hprime := hprime_13987, heq := rfl },
  { C := 3380195, D := 1824768, P := 2206422667451, Q := 2043587669760, lo := 943886, hi := 1887768, k := 7901540698415, N0 := 55623894311194250314356674509226456785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (156326455746883, 1), (14755082540931932473, 1)], hprime := hprime_13988, heq := rfl },
  { C := 3380195, D := 1824768, P := 2206362679613, Q := 2043532108800, lo := 943995, hi := 1887988, k := 7900407052265, N0 := 55620869759814984835379450207099635735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (44123, 1), (47737, 1), (156434419059294099271577, 1)], hprime := hprime_13989, heq := rfl },
  { C := 3380195, D := 1824768, P := 2206282695829, Q := 2043458027520, lo := 944142, hi := 1888281, k := 7898895524065, N0 := 55616837152559517293422953301148917535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (701, 1), (106130279870337597719040425239, 1)], hprime := hprime_13990, heq := rfl },
  { C := 3380195, D := 1824768, P := 2206222707991, Q := 2043402466560, lo := 944252, hi := 1888500, k := 7897761877915, N0 := 55613812793055581459465432244349661285, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (941, 1), (114319, 1), (3638951161, 1), (44295488573617, 1)], hprime := hprime_13991, heq := rfl },
  { C := 3380195, D := 1824768, P := 2206182716099, Q := 2043365425920, lo := 944325, hi := 1888647, k := 7897006113815, N0 := 55611796599070893199927014217275767785, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (41, 1), (53, 1), (3729731, 1), (175933349, 1), (120221071039117, 1)], hprime := hprime_13992, heq := rfl },
  { C := 3380195, D := 1824768, P := 2205682817449, Q := 2042902417920, lo := 945242, hi := 1890480, k := 7887559062565, N0 := 55586597257972944964942019607330819035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4241, 1), (2622469, 1), (207254604359229568340821, 1)], hprime := hprime_13993, heq := rfl },
  { C := 3380195, D := 1824768, P := 2205442866097, Q := 2042680174080, lo := 945683, hi := 1891362, k := 7883024477965, N0 := 55574503602642271773786085073734357235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (32491, 1), (423887, 1), (167330515968616323151117, 1)], hprime := hprime_13994, heq := rfl },
  { C := 3380195, D := 1824768, P := 2205342886367, Q := 2042587572480, lo := 945866, hi := 1891730, k := 7881135067715, N0 := 55569464967906944130487178443136855485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (641, 1), (8489639, 1), (253450007, 1), (3987451058917, 1)], hprime := hprime_13995, heq := rfl },
  { C := 3380195, D := 1824768, P := 2205282898529, Q := 2042532011520, lo := 945977, hi := 1891950, k := 7880001421565, N0 := 55566441896708793055947664890679820035, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (1852789, 1), (4742887417, 1), (4947441560855681, 1)], hprime := hprime_13996, heq := rfl },
  { C := 3380195, D := 1824768, P := 2205142926907, Q := 2042402369280, lo := 946234, hi := 1892466, k := 7877356247215, N0 := 55559388383705323290388305343826011985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (6110009, 1), (22180913012315801303196563, 1)], hprime := hprime_13997, heq := rfl },
  { C := 3380195, D := 1824768, P := 2205082939069, Q := 2042346808320, lo := 946345, hi := 1892687, k := 7876222601065, N0 := 55556365586614785994448367856122640535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (89, 2), (81272897, 1), (188350685869410210703, 1)], hprime := hprime_13998, heq := rfl },
  { C := 3380195, D := 1824768, P := 2204982959339, Q := 2042254206720, lo := 946529, hi := 1893055, k := 7874333190815, N0 := 55551327774202299686948189419786130785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1991387, 1), (1502578873319, 1), (769864389601303, 1)], hprime := hprime_13999, heq := rfl }]
