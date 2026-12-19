-- fac_part_13.lean (t387): gap-table entries 5200..5599 (400 entries).
-- hprime_5200.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_5200 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 2), (23, 1), (167, 1), (125353, 1), (2140987688691561858337699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP167
  · exact FacP3.primeP125353
  · exact FacP25.primeP2140987688691561858337699

private theorem hprime_5201 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (397, 1), (136949, 1), (13473751, 1), (1026633387724911910943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP397
  · exact FacP3.primeP136949
  · exact FacP8.primeP13473751
  · exact FacP23.primeP1026633387724911910943

private theorem hprime_5202 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (211, 1), (59720132274368987, 1), (621665002061920039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP211
  · exact FacP20.primeP59720132274368987
  · exact FacP21.primeP621665002061920039

private theorem hprime_5203 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (167, 1), (173, 1), (30013, 1), (822459343291, 1), (252058941700771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP167
  · exact FacP0.primeP173
  · exact FacP2.primeP30013
  · exact FacP15.primeP822459343291
  · exact FacP18.primeP252058941700771

private theorem hprime_5204 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (100417391, 1), (213069289, 1), (123337381436074783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP100417391
  · exact FacP10.primeP213069289
  · exact FacP20.primeP123337381436074783

private theorem hprime_5205 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (19997, 1), (810156559, 1), (479441006005138703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP1.primeP19997
  · exact FacP11.primeP810156559
  · exact FacP21.primeP479441006005138703

private theorem hprime_5206 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (9773707, 1), (2573654420221, 1), (81958546748341793, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP9773707
  · exact FacP16.primeP2573654420221
  · exact FacP20.primeP81958546748341793

private theorem hprime_5207 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2162258094629, 1), (1652562598876269551578859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP16.primeP2162258094629
  · exact FacP25.primeP1652562598876269551578859

private theorem hprime_5208 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (15374167, 1), (315622920277393252427099753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP8.primeP15374167
  · exact FacP27.primeP315622920277393252427099753

private theorem hprime_5209 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (433889, 1), (444131, 1), (1339752361, 1), (13172728221683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP5.primeP433889
  · exact FacP5.primeP444131
  · exact FacP11.primeP1339752361
  · exact FacP16.primeP13172728221683

private theorem hprime_5210 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (141204367, 1), (2887474663, 1), (619515128100523201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP10.primeP141204367
  · exact FacP12.primeP2887474663
  · exact FacP21.primeP619515128100523201

private theorem hprime_5211 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (359, 1), (25309, 1), (20664618761, 1), (4002859748036041973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP359
  · exact FacP1.primeP25309
  · exact FacP13.primeP20664618761
  · exact FacP21.primeP4002859748036041973

private theorem hprime_5212 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (163, 1), (3701, 1), (2356128687373, 1), (35954658908862007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP163
  · exact FacP0.primeP3701
  · exact FacP16.primeP2356128687373
  · exact FacP20.primeP35954658908862007

private theorem hprime_5213 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (127, 1), (881, 1), (4116081513851798992787785530631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP127
  · exact FacP0.primeP881
  · exact FacP29.primeP4116081513851798992787785530631

private theorem hprime_5214 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (41, 1), (660503, 1), (1865492247569, 1), (14143045886086471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP5.primeP660503
  · exact FacP16.primeP1865492247569
  · exact FacP19.primeP14143045886086471

private theorem hprime_5215 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (10567, 1), (16619, 1), (2780801, 1), (13618816555142472042389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP10567
  · exact FacP1.primeP16619
  · exact FacP6.primeP2780801
  · exact FacP24.primeP13618816555142472042389

private theorem hprime_5216 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (145109, 1), (4291099957, 1), (22766318991258328853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP3.primeP145109
  · exact FacP12.primeP4291099957
  · exact FacP22.primeP22766318991258328853

private theorem hprime_5217 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 2), (23, 1), (47, 1), (331, 1), (1753974553, 1), (32582217124265842703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP331
  · exact FacP11.primeP1753974553
  · exact FacP22.primeP32582217124265842703

private theorem hprime_5218 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (1993, 1), (12016387, 1), (488123032609, 1), (3382027919453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP1993
  · exact FacP8.primeP12016387
  · exact FacP15.primeP488123032609
  · exact FacP16.primeP3382027919453

private theorem hprime_5219 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (43, 1), (577, 1), (4127, 1), (701507, 1), (1316804299, 1), (1588214597273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP577
  · exact FacP0.primeP4127
  · exact FacP5.primeP701507
  · exact FacP11.primeP1316804299
  · exact FacP15.primeP1588214597273

private theorem hprime_5220 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (59, 1), (3023508801571660694069326975219, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP29.primeP3023508801571660694069326975219

private theorem hprime_5221 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (167, 1), (1597, 1), (9439, 1), (298344891588692527785274283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP167
  · exact FacP0.primeP1597
  · exact FacP1.primeP9439
  · exact FacP27.primeP298344891588692527785274283

private theorem hprime_5222 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (1737314780029459, 1), (8156362727927067847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP19.primeP1737314780029459
  · exact FacP22.primeP8156362727927067847

private theorem hprime_5223 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (221455357, 1), (457136694403443786466113289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP221455357
  · exact FacP27.primeP457136694403443786466113289

private theorem hprime_5224 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (308561191, 1), (383581231156679135073735179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP308561191
  · exact FacP27.primeP383581231156679135073735179

private theorem hprime_5225 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (7206743, 1), (49874261236747, 1), (2089104095875919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP7206743
  · exact FacP17.primeP49874261236747
  · exact FacP19.primeP2089104095875919

private theorem hprime_5226 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (313, 1), (19438098192101, 1), (586993193336937486889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP313
  · exact FacP17.primeP19438098192101
  · exact FacP23.primeP586993193336937486889

private theorem hprime_5227 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 3), (818802018929, 1), (1733388123991533120857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP15.primeP818802018929
  · exact FacP23.primeP1733388123991533120857

private theorem hprime_5228 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (750784550514433189593241323082508123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP750784550514433189593241323082508123

private theorem hprime_5229 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (79, 1), (829, 1), (1436909, 1), (16703809021, 1), (187265464489097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP79
  · exact FacP0.primeP829
  · exact FacP6.primeP1436909
  · exact FacP13.primeP16703809021
  · exact FacP18.primeP187265464489097

private theorem hprime_5230 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (6607, 1), (7481, 1), (63067, 1), (151253, 1), (353063148415600393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP6607
  · exact FacP0.primeP7481
  · exact FacP2.primeP63067
  · exact FacP3.primeP151253
  · exact FacP21.primeP353063148415600393

private theorem hprime_5231 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (131, 1), (317, 1), (7741, 1), (71197761839, 1), (42869723860279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP131
  · exact FacP0.primeP317
  · exact FacP0.primeP7741
  · exact FacP14.primeP71197761839
  · exact FacP17.primeP42869723860279

private theorem hprime_5232 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 2), (29, 2), (742716341192258974329373809317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP28.primeP742716341192258974329373809317

private theorem hprime_5233 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (367809509, 1), (312019252087162857370321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP10.primeP367809509
  · exact FacP25.primeP312019252087162857370321

private theorem hprime_5234 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (231945755900115375649717299426430837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP231945755900115375649717299426430837

private theorem hprime_5235 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (2048631199, 1), (1261426140181, 1), (4922343975209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP12.primeP2048631199
  · exact FacP15.primeP1261426140181
  · exact FacP16.primeP4922343975209

private theorem hprime_5236 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (28619, 1), (31397, 1), (15588701, 1), (9453185039, 1), (26964977183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP28619
  · exact FacP2.primeP31397
  · exact FacP8.primeP15588701
  · exact FacP13.primeP9453185039
  · exact FacP13.primeP26964977183

private theorem hprime_5237 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (124378226228492969050485017522533307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP124378226228492969050485017522533307

private theorem hprime_5238 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (43, 1), (345881, 1), (1731721, 1), (5366447, 1), (46735707210821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP43
  · exact FacP4.primeP345881
  · exact FacP6.primeP1731721
  · exact FacP7.primeP5366447
  · exact FacP17.primeP46735707210821

private theorem hprime_5239 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7821418298295702025103368302172715003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP7821418298295702025103368302172715003

private theorem hprime_5240 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (101, 1), (72245710742520631926302103320909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP101
  · exact FacP29.primeP72245710742520631926302103320909

private theorem hprime_5241 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (34687, 1), (1663752725454094504791858765479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP2.primeP34687
  · exact FacP28.primeP1663752725454094504791858765479

private theorem hprime_5242 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (97, 1), (587, 1), (190633, 1), (3491347, 1), (70780763, 1), (7894208471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP97
  · exact FacP0.primeP587
  · exact FacP4.primeP190633
  · exact FacP7.primeP3491347
  · exact FacP9.primeP70780763
  · exact FacP12.primeP7894208471

private theorem hprime_5243 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (16573, 1), (4810629648079, 1), (15025175822031484363, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP16573
  · exact FacP16.primeP4810629648079
  · exact FacP22.primeP15025175822031484363

private theorem hprime_5244 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (722273, 1), (15500557772739743884670679269, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP5.primeP722273
  · exact FacP27.primeP15500557772739743884670679269

private theorem hprime_5245 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (50599, 1), (37587176951, 1), (256338549164870483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP2.primeP50599
  · exact FacP13.primeP37587176951
  · exact FacP21.primeP256338549164870483

private theorem hprime_5246 : ∀ q e, (q, e) ∈ [(5, 1), (17, 1), (36992689127, 1), (23232392057927432180431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP17
  · exact FacP13.primeP36992689127
  · exact FacP24.primeP23232392057927432180431

private theorem hprime_5247 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7819394213396368816377217953321101833, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP7819394213396368816377217953321101833

private theorem hprime_5248 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3515801, 1), (352222108413907, 1), (5370023933931047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP3515801
  · exact FacP18.primeP352222108413907
  · exact FacP19.primeP5370023933931047

private theorem hprime_5249 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1632698265548280037, 1), (4788998428453235027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP21.primeP1632698265548280037
  · exact FacP22.primeP4788998428453235027

private theorem hprime_5250 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (29, 1), (53, 1), (149407319, 1), (653156600479807901941369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP10.primeP149407319
  · exact FacP25.primeP653156600479807901941369

private theorem hprime_5251 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (277574558131158739457113352479875367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP277574558131158739457113352479875367

private theorem hprime_5252 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (103, 1), (139439369293687, 1), (544356012890021212171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP103
  · exact FacP18.primeP139439369293687
  · exact FacP23.primeP544356012890021212171

private theorem hprime_5253 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (5009677, 1), (116763671, 1), (431125801279012161661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP7.primeP5009677
  · exact FacP10.primeP116763671
  · exact FacP23.primeP431125801279012161661

private theorem hprime_5254 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (37, 1), (541, 1), (66137, 1), (223809357325589472137069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP37
  · exact FacP0.primeP541
  · exact FacP3.primeP66137
  · exact FacP25.primeP223809357325589472137069

private theorem hprime_5255 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (461, 1), (30803, 1), (92767, 1), (930847, 1), (25944019, 1), (351762647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP461
  · exact FacP2.primeP30803
  · exact FacP3.primeP92767
  · exact FacP5.primeP930847
  · exact FacP8.primeP25944019
  · exact FacP10.primeP351762647

private theorem hprime_5256 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (41, 1), (283, 1), (2808917220113714041262165845697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP283
  · exact FacP29.primeP2808917220113714041262165845697

private theorem hprime_5257 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (67, 1), (5711, 1), (6619, 1), (2040707107, 1), (1940388711210791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP67
  · exact FacP0.primeP5711
  · exact FacP0.primeP6619
  · exact FacP12.primeP2040707107
  · exact FacP19.primeP1940388711210791

private theorem hprime_5258 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2269, 1), (6502356014719, 1), (50799148661382794293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2269
  · exact FacP16.primeP6502356014719
  · exact FacP22.primeP50799148661382794293

private theorem hprime_5259 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (9091, 1), (62216197, 1), (812800974564142986184027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP9091
  · exact FacP9.primeP62216197
  · exact FacP25.primeP812800974564142986184027

private theorem hprime_5260 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (313, 1), (119569, 1), (31999443523392983492764145189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP313
  · exact FacP3.primeP119569
  · exact FacP28.primeP31999443523392983492764145189

private theorem hprime_5261 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (19, 1), (2857627879, 1), (72929885447, 1), (216535454579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP12.primeP2857627879
  · exact FacP14.primeP72929885447
  · exact FacP14.primeP216535454579

private theorem hprime_5262 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (82561, 1), (28623779, 1), (72298854029, 1), (298823397689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP82561
  · exact FacP8.primeP28623779
  · exact FacP14.primeP72298854029
  · exact FacP15.primeP298823397689

private theorem hprime_5263 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1789, 1), (26153, 1), (7478359765337, 1), (22332769330288979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1789
  · exact FacP1.primeP26153
  · exact FacP16.primeP7478359765337
  · exact FacP20.primeP22332769330288979

private theorem hprime_5264 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (19507978124749669, 1), (38407291987680313213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP20.primeP19507978124749669
  · exact FacP22.primeP38407291987680313213

private theorem hprime_5265 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (109, 1), (33863, 1), (190249, 1), (472921, 1), (276368159, 1), (85130442679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP109
  · exact FacP2.primeP33863
  · exact FacP4.primeP190249
  · exact FacP5.primeP472921
  · exact FacP10.primeP276368159
  · exact FacP14.primeP85130442679

private theorem hprime_5266 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (389, 1), (6211963, 1), (3233217008308316280423073327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP389
  · exact FacP7.primeP6211963
  · exact FacP27.primeP3233217008308316280423073327

private theorem hprime_5267 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (127, 1), (229, 1), (65981, 1), (7526748100369155926517449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP127
  · exact FacP0.primeP229
  · exact FacP3.primeP65981
  · exact FacP26.primeP7526748100369155926517449

private theorem hprime_5268 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (5147, 1), (105811547, 1), (36694033281682291285273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP5147
  · exact FacP9.primeP105811547
  · exact FacP24.primeP36694033281682291285273

private theorem hprime_5269 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (739, 1), (827, 1), (6517213, 1), (188045632581453687021913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP739
  · exact FacP0.primeP827
  · exact FacP7.primeP6517213
  · exact FacP25.primeP188045632581453687021913

private theorem hprime_5270 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1979, 1), (202751, 1), (3373696313887, 1), (2361641575556387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1979
  · exact FacP4.primeP202751
  · exact FacP16.primeP3373696313887
  · exact FacP19.primeP2361641575556387

private theorem hprime_5271 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (1039, 1), (461443, 1), (7991453, 1), (19000870623093606283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1039
  · exact FacP5.primeP461443
  · exact FacP7.primeP7991453
  · exact FacP22.primeP19000870623093606283

private theorem hprime_5272 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (190406274241579232818621141297375903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP190406274241579232818621141297375903

private theorem hprime_5273 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1583, 1), (366259, 1), (1291607231759077946550477371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1583
  · exact FacP4.primeP366259
  · exact FacP27.primeP1291607231759077946550477371

private theorem hprime_5274 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (389, 1), (1302161648719, 1), (3739634472202798041941, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP389
  · exact FacP15.primeP1302161648719
  · exact FacP24.primeP3739634472202798041941

private theorem hprime_5275 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (661, 1), (1132877998919416791013920130691693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP661
  · exact FacP30.primeP1132877998919416791013920130691693

private theorem hprime_5276 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (11831, 1), (851580427, 1), (446576179732219682371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP11831
  · exact FacP11.primeP851580427
  · exact FacP23.primeP446576179732219682371

private theorem hprime_5277 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (67, 1), (467, 1), (36739, 1), (159754209359, 1), (11210156569749799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP67
  · exact FacP0.primeP467
  · exact FacP2.primeP36739
  · exact FacP14.primeP159754209359
  · exact FacP19.primeP11210156569749799

private theorem hprime_5278 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (283, 1), (11261, 1), (883251137213, 1), (6767462700416591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP0.primeP283
  · exact FacP1.primeP11261
  · exact FacP15.primeP883251137213
  · exact FacP19.primeP6767462700416591

private theorem hprime_5279 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (502602196580597, 1), (1489444873043547696151, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP18.primeP502602196580597
  · exact FacP23.primeP1489444873043547696151

private theorem hprime_5280 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (164108629939, 1), (3228211308957507549793, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP14.primeP164108629939
  · exact FacP24.primeP3228211308957507549793

private theorem hprime_5281 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (31, 1), (1031, 1), (4389997, 1), (2688988387, 1), (312254870310709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP1031
  · exact FacP7.primeP4389997
  · exact FacP12.primeP2688988387
  · exact FacP18.primeP312254870310709

private theorem hprime_5282 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (59, 1), (313, 1), (22922161, 1), (17225041979522837136169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP0.primeP313
  · exact FacP8.primeP22922161
  · exact FacP24.primeP17225041979522837136169

private theorem hprime_5283 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (12253, 1), (12217746547081598964262666428601, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP12253
  · exact FacP29.primeP12217746547081598964262666428601

private theorem hprime_5284 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (307, 1), (7007347, 1), (347921583123242942646372613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP307
  · exact FacP7.primeP7007347
  · exact FacP27.primeP347921583123242942646372613

private theorem hprime_5285 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (107, 1), (42491, 1), (54270323, 1), (8342486401057523581171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP107
  · exact FacP2.primeP42491
  · exact FacP9.primeP54270323
  · exact FacP24.primeP8342486401057523581171

private theorem hprime_5286 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (67, 1), (73, 1), (757, 1), (4273, 1), (5302997431, 1), (2188451297477303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP67
  · exact FacP0.primeP73
  · exact FacP0.primeP757
  · exact FacP0.primeP4273
  · exact FacP12.primeP5302997431
  · exact FacP19.primeP2188451297477303

private theorem hprime_5287 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3194974943, 1), (5613960457363, 1), (435317943227509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP12.primeP3194974943
  · exact FacP16.primeP5613960457363
  · exact FacP18.primeP435317943227509

private theorem hprime_5288 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (149678042691763346720288975277386039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP149678042691763346720288975277386039

private theorem hprime_5289 : ∀ q e, (q, e) ∈ [(13, 1), (37, 1), (21767, 1), (20825839, 1), (235743019, 1), (1628283731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP13
  · exact FacP0.primeP37
  · exact FacP1.primeP21767
  · exact FacP8.primeP20825839
  · exact FacP10.primeP235743019
  · exact FacP11.primeP1628283731

private theorem hprime_5290 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (239, 1), (43543, 1), (192931, 1), (29808956915785572934553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP239
  · exact FacP2.primeP43543
  · exact FacP4.primeP192931
  · exact FacP24.primeP29808956915785572934553

private theorem hprime_5291 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (109, 1), (601, 1), (21023, 1), (12036847, 1), (5002471328722672811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP109
  · exact FacP0.primeP601
  · exact FacP1.primeP21023
  · exact FacP8.primeP12036847
  · exact FacP22.primeP5002471328722672811

private theorem hprime_5292 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (3296233, 1), (4829214686049670625530032179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP7.primeP3296233
  · exact FacP27.primeP4829214686049670625530032179

private theorem hprime_5293 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (91136559821, 1), (85647707111193918032777737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP14.primeP91136559821
  · exact FacP26.primeP85647707111193918032777737

private theorem hprime_5294 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (23, 1), (59791, 1), (120977560620817, 1), (238279361373259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP59791
  · exact FacP18.primeP120977560620817
  · exact FacP18.primeP238279361373259

private theorem hprime_5295 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (93637, 1), (983149, 1), (1334719649, 1), (44427480101269, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP3.primeP93637
  · exact FacP5.primeP983149
  · exact FacP11.primeP1334719649
  · exact FacP17.primeP44427480101269

private theorem hprime_5296 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (83, 1), (4339, 1), (4817, 1), (10024591, 1), (280454023, 1), (831491677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP83
  · exact FacP0.primeP4339
  · exact FacP0.primeP4817
  · exact FacP8.primeP10024591
  · exact FacP10.primeP280454023
  · exact FacP11.primeP831491677

private theorem hprime_5297 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (251, 1), (26717, 1), (111526973995773213084523369367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP251
  · exact FacP1.primeP26717
  · exact FacP28.primeP111526973995773213084523369367

private theorem hprime_5298 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1823, 1), (16007, 1), (17467, 1), (146167091419, 1), (47851595659267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1823
  · exact FacP1.primeP16007
  · exact FacP1.primeP17467
  · exact FacP14.primeP146167091419
  · exact FacP17.primeP47851595659267

private theorem hprime_5299 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7803615340886157404471887131506883907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP7803615340886157404471887131506883907

private theorem hprime_5300 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (2347, 1), (9353867, 1), (544658071, 1), (12506981991218111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2347
  · exact FacP8.primeP9353867
  · exact FacP11.primeP544658071
  · exact FacP19.primeP12506981991218111

private theorem hprime_5301 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (17060807, 1), (43823381930248913496511296349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP17060807
  · exact FacP28.primeP43823381930248913496511296349

private theorem hprime_5302 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4733, 1), (15136526649367594172796490511611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4733
  · exact FacP29.primeP15136526649367594172796490511611

private theorem hprime_5303 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (17, 1), (23, 1), (1481, 1), (118897, 1), (44978177, 1), (222105099002606447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP1481
  · exact FacP3.primeP118897
  · exact FacP9.primeP44978177
  · exact FacP20.primeP222105099002606447

private theorem hprime_5304 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2017, 1), (15937, 1), (61631, 1), (797507, 1), (22172261, 1), (189785673541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2017
  · exact FacP1.primeP15937
  · exact FacP2.primeP61631
  · exact FacP5.primeP797507
  · exact FacP8.primeP22172261
  · exact FacP14.primeP189785673541

private theorem hprime_5305 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (149013762628601747, 1), (52341286506331965061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP20.primeP149013762628601747
  · exact FacP22.primeP52341286506331965061

private theorem hprime_5306 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (661, 1), (719, 1), (70722961, 1), (85910563, 1), (258741503894099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP661
  · exact FacP0.primeP719
  · exact FacP9.primeP70722961
  · exact FacP9.primeP85910563
  · exact FacP18.primeP258741503894099

private theorem hprime_5307 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (12617257, 1), (59213863160109753331790593517, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP12617257
  · exact FacP28.primeP59213863160109753331790593517

private theorem hprime_5308 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (268922879631349210306181827949434631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP30.primeP268922879631349210306181827949434631

private theorem hprime_5309 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1373, 1), (544092195222658166263562465195959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1373
  · exact FacP30.primeP544092195222658166263562465195959

private theorem hprime_5310 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3563086907964375054804103897275964097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP3563086907964375054804103897275964097

private theorem hprime_5311 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (263, 1), (2423, 1), (19260719, 1), (178909781, 1), (886642370293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP263
  · exact FacP0.primeP2423
  · exact FacP8.primeP19260719
  · exact FacP10.primeP178909781
  · exact FacP15.primeP886642370293

private theorem hprime_5312 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (683, 1), (82171, 1), (1904537, 1), (12289457, 1), (10727910682043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP683
  · exact FacP3.primeP82171
  · exact FacP6.primeP1904537
  · exact FacP8.primeP12289457
  · exact FacP16.primeP10727910682043

private theorem hprime_5313 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (37, 1), (3187, 1), (81017, 1), (85361, 1), (183160890941093260457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP3187
  · exact FacP3.primeP81017
  · exact FacP3.primeP85361
  · exact FacP23.primeP183160890941093260457

private theorem hprime_5314 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29803, 1), (2379331, 1), (12457641113, 1), (352256277229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP2.primeP29803
  · exact FacP6.primeP2379331
  · exact FacP13.primeP12457641113
  · exact FacP15.primeP352256277229

private theorem hprime_5315 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (61, 1), (2464676518685056712355041451417551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP61
  · exact FacP30.primeP2464676518685056712355041451417551

private theorem hprime_5316 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (61, 1), (252592986857013343, 1), (505960984252783607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP61
  · exact FacP21.primeP252592986857013343
  · exact FacP21.primeP505960984252783607

private theorem hprime_5317 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (97, 1), (220624087, 1), (183305266220605204966039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP97
  · exact FacP10.primeP220624087
  · exact FacP25.primeP183305266220605204966039

private theorem hprime_5318 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (953, 1), (47733313297, 1), (546229899290137227097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP953
  · exact FacP14.primeP47733313297
  · exact FacP23.primeP546229899290137227097

private theorem hprime_5319 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (3329650381, 1), (637457504237, 1), (27055008281207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP12.primeP3329650381
  · exact FacP15.primeP637457504237
  · exact FacP17.primeP27055008281207

private theorem hprime_5320 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (13687, 1), (15661, 1), (3678967, 1), (189309283897054952441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP13687
  · exact FacP1.primeP15661
  · exact FacP7.primeP3678967
  · exact FacP23.primeP189309283897054952441

private theorem hprime_5321 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (31, 1), (31608683562845049723779229762551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP29.primeP31608683562845049723779229762551

private theorem hprime_5322 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (581113151, 1), (6129120201332126609713301237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP581113151
  · exact FacP27.primeP6129120201332126609713301237

private theorem hprime_5323 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (829, 1), (494794556601458749976570157917807, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP829
  · exact FacP30.primeP494794556601458749976570157917807

private theorem hprime_5324 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (683, 1), (35060776683949, 1), (4249277008548904769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP683
  · exact FacP17.primeP35060776683949
  · exact FacP21.primeP4249277008548904769

private theorem hprime_5325 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (59, 1), (613, 1), (197709553, 1), (35154924532679049341069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP59
  · exact FacP0.primeP613
  · exact FacP10.primeP197709553
  · exact FacP24.primeP35154924532679049341069

private theorem hprime_5326 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (29, 1), (53, 1), (3617, 1), (1966031, 1), (3482914753789066672723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP3617
  · exact FacP6.primeP1966031
  · exact FacP24.primeP3482914753789066672723

private theorem hprime_5327 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (173, 1), (313, 1), (1671723105473, 1), (8242222312511566439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP173
  · exact FacP0.primeP313
  · exact FacP15.primeP1671723105473
  · exact FacP22.primeP8242222312511566439

private theorem hprime_5328 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (44454495961, 1), (461929457494713394493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP14.primeP44454495961
  · exact FacP23.primeP461929457494713394493

private theorem hprime_5329 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (3022707448268318455855922054950613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP30.primeP3022707448268318455855922054950613

private theorem hprime_5330 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (101, 1), (842587, 1), (427859104207, 1), (172055431859317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP101
  · exact FacP5.primeP842587
  · exact FacP15.primeP427859104207
  · exact FacP18.primeP172055431859317

private theorem hprime_5331 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (113, 1), (419, 1), (887, 1), (24977, 1), (280024571387221614642841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP113
  · exact FacP0.primeP419
  · exact FacP0.primeP887
  · exact FacP1.primeP24977
  · exact FacP25.primeP280024571387221614642841

private theorem hprime_5332 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (41, 1), (5743, 1), (642374371, 1), (60157506985852290403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP5743
  · exact FacP11.primeP642374371
  · exact FacP22.primeP60157506985852290403

private theorem hprime_5333 : ∀ q e, (q, e) ∈ [(5, 5), (7, 1), (89, 1), (173, 1), (661, 1), (1277, 1), (43481, 1), (1492856093016575999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP0.primeP173
  · exact FacP0.primeP661
  · exact FacP0.primeP1277
  · exact FacP2.primeP43481
  · exact FacP21.primeP1492856093016575999

private theorem hprime_5334 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (38640421109, 1), (72967519879, 1), (347482215557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP13.primeP38640421109
  · exact FacP14.primeP72967519879
  · exact FacP15.primeP347482215557

private theorem hprime_5335 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (139, 1), (197, 1), (7499, 1), (4232897381, 1), (47452313882396039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP139
  · exact FacP0.primeP197
  · exact FacP0.primeP7499
  · exact FacP12.primeP4232897381
  · exact FacP20.primeP47452313882396039

private theorem hprime_5336 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (71, 1), (599, 1), (6659, 1), (11243, 1), (402089, 1), (36781443464349187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP71
  · exact FacP0.primeP599
  · exact FacP0.primeP6659
  · exact FacP1.primeP11243
  · exact FacP5.primeP402089
  · exact FacP20.primeP36781443464349187

private theorem hprime_5337 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (39249478550037668639578162089938053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP30.primeP39249478550037668639578162089938053

private theorem hprime_5338 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (9391968524644631, 1), (79385311759224819533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP19.primeP9391968524644631
  · exact FacP22.primeP79385311759224819533

private theorem hprime_5339 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (47, 1), (233, 1), (264643, 1), (14451888314447970427215439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP47
  · exact FacP0.primeP233
  · exact FacP4.primeP264643
  · exact FacP26.primeP14451888314447970427215439

private theorem hprime_5340 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (109, 1), (5815413341, 1), (289546836232567908267701, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP109
  · exact FacP12.primeP5815413341
  · exact FacP25.primeP289546836232567908267701

private theorem hprime_5341 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (41129873, 1), (90574259, 1), (859469308937496877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP9.primeP41129873
  · exact FacP9.primeP90574259
  · exact FacP21.primeP859469308937496877

private theorem hprime_5342 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (29, 1), (2833, 1), (394487872126825339670658856069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP2833
  · exact FacP28.primeP394487872126825339670658856069

private theorem hprime_5343 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (2822713, 1), (6440359666992808912137382109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP6.primeP2822713
  · exact FacP27.primeP6440359666992808912137382109

private theorem hprime_5344 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4051, 1), (161071, 1), (3150197458068355822906662841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4051
  · exact FacP3.primeP161071
  · exact FacP27.primeP3150197458068355822906662841

private theorem hprime_5345 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (2013619, 1), (192091072315308749914508591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP6.primeP2013619
  · exact FacP26.primeP192091072315308749914508591

private theorem hprime_5346 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7785428752024340734021485821420093377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP7785428752024340734021485821420093377

private theorem hprime_5347 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2100167, 1), (146492363, 1), (2421644630543002459369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP2100167
  · exact FacP10.primeP146492363
  · exact FacP23.primeP2421644630543002459369

private theorem hprime_5348 : ∀ q e, (q, e) ∈ [(7, 1), (17, 2), (23, 1), (29, 1), (191, 1), (311, 1), (18253, 1), (1832318239449752288891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP191
  · exact FacP0.primeP311
  · exact FacP1.primeP18253
  · exact FacP23.primeP1832318239449752288891

private theorem hprime_5349 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (24977, 1), (311639235822710089153394758033033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP24977
  · exact FacP29.primeP311639235822710089153394758033033

private theorem hprime_5350 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (67, 1), (2223533452945454697230107392512783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP30.primeP2223533452945454697230107392512783

private theorem hprime_5351 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (22147, 1), (1711120181, 1), (7076928165478060663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP22147
  · exact FacP11.primeP1711120181
  · exact FacP22.primeP7076928165478060663

private theorem hprime_5352 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1952498020256873, 1), (456467177847440713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP19.primeP1952498020256873
  · exact FacP21.primeP456467177847440713

private theorem hprime_5353 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (421, 1), (577, 1), (983, 1), (259703101321, 1), (12008645459970637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP421
  · exact FacP0.primeP577
  · exact FacP0.primeP983
  · exact FacP15.primeP259703101321
  · exact FacP19.primeP12008645459970637

private theorem hprime_5354 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (79513997, 1), (2504797597, 1), (17865154592188349389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP79513997
  · exact FacP12.primeP2504797597
  · exact FacP22.primeP17865154592188349389

private theorem hprime_5355 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (251, 1), (2355984562874253539374225653836389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP251
  · exact FacP30.primeP2355984562874253539374225653836389

private theorem hprime_5356 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (71, 1), (563, 1), (3725636269734920770406414835421, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP0.primeP563
  · exact FacP29.primeP3725636269734920770406414835421

private theorem hprime_5357 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (149, 1), (307, 1), (536273, 1), (64341323279, 1), (120246590428997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP149
  · exact FacP0.primeP307
  · exact FacP5.primeP536273
  · exact FacP14.primeP64341323279
  · exact FacP18.primeP120246590428997

private theorem hprime_5358 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (330227, 1), (6707939860874829683951914939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP330227
  · exact FacP27.primeP6707939860874829683951914939

private theorem hprime_5359 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (34757, 1), (4865441160871, 1), (4401863010731668717, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP34757
  · exact FacP16.primeP4865441160871
  · exact FacP22.primeP4401863010731668717

private theorem hprime_5360 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (137, 1), (523, 1), (1523, 1), (56693384951953351618526269, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP137
  · exact FacP0.primeP523
  · exact FacP0.primeP1523
  · exact FacP26.primeP56693384951953351618526269

private theorem hprime_5361 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (2803, 1), (32957, 1), (424034313882377465408229821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP2803
  · exact FacP2.primeP32957
  · exact FacP27.primeP424034313882377465408229821

private theorem hprime_5362 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (89, 1), (2441318323, 1), (35802020834843932230361939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP12.primeP2441318323
  · exact FacP26.primeP35802020834843932230361939

private theorem hprime_5363 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (1733, 1), (30391, 1), (83813783, 1), (607394751497981423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP1733
  · exact FacP2.primeP30391
  · exact FacP9.primeP83813783
  · exact FacP21.primeP607394751497981423

private theorem hprime_5364 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 2), (79, 1), (258031, 1), (289019, 1), (1098467037214317444307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP4.primeP258031
  · exact FacP4.primeP289019
  · exact FacP23.primeP1098467037214317444307

private theorem hprime_5365 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (411491, 1), (1260691, 1), (1434234539907795576262043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP411491
  · exact FacP6.primeP1260691
  · exact FacP25.primeP1434234539907795576262043

private theorem hprime_5366 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (47, 1), (443, 1), (36877, 1), (206351, 1), (142413563, 1), (1136882375803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP47
  · exact FacP0.primeP443
  · exact FacP2.primeP36877
  · exact FacP4.primeP206351
  · exact FacP10.primeP142413563
  · exact FacP15.primeP1136882375803

private theorem hprime_5367 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (463, 1), (10766617, 1), (1126778803, 1), (894311195142797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP463
  · exact FacP8.primeP10766617
  · exact FacP11.primeP1126778803
  · exact FacP18.primeP894311195142797

private theorem hprime_5368 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (23689, 1), (31401589296790743945510258882871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP23689
  · exact FacP29.primeP31401589296790743945510258882871

private theorem hprime_5369 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (31, 1), (37, 1), (157, 1), (965114301756674295907868003263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP37
  · exact FacP0.primeP157
  · exact FacP28.primeP965114301756674295907868003263

private theorem hprime_5370 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (79, 1), (9592447, 1), (51656824936017025728752669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP8.primeP9592447
  · exact FacP26.primeP51656824936017025728752669

private theorem hprime_5371 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2054029013891401409901941808933369911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP2054029013891401409901941808933369911

private theorem hprime_5372 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (557, 1), (53408739744260025585918293654111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP557
  · exact FacP29.primeP53408739744260025585918293654111

private theorem hprime_5373 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (11551, 1), (507038671464823, 1), (121429445274234761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP11551
  · exact FacP18.primeP507038671464823
  · exact FacP20.primeP121429445274234761

private theorem hprime_5374 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (14188593648883, 1), (888291727427890962307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP17.primeP14188593648883
  · exact FacP23.primeP888291727427890962307

private theorem hprime_5375 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (97132982363, 1), (80040031652622182824347593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP14.primeP97132982363
  · exact FacP26.primeP80040031652622182824347593

private theorem hprime_5376 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (63667, 1), (1183411, 1), (13109197, 1), (752792847351505253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP63667
  · exact FacP6.primeP1183411
  · exact FacP8.primeP13109197
  · exact FacP21.primeP752792847351505253

private theorem hprime_5377 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (103619, 1), (2212229, 1), (9735073, 1), (535570620045239201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP103619
  · exact FacP6.primeP2212229
  · exact FacP8.primeP9735073
  · exact FacP21.primeP535570620045239201

private theorem hprime_5378 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (51637, 1), (842801, 1), (1114031, 1), (160333033726973404831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP51637
  · exact FacP5.primeP842801
  · exact FacP6.primeP1114031
  · exact FacP23.primeP160333033726973404831

private theorem hprime_5379 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (23, 1), (43, 1), (196556852081, 1), (15124913183461954127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP14.primeP196556852081
  · exact FacP22.primeP15124913183461954127

private theorem hprime_5380 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (607, 1), (2657568181, 1), (69830986063119741634513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP0.primeP607
  · exact FacP12.primeP2657568181
  · exact FacP24.primeP69830986063119741634513

private theorem hprime_5381 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (67, 1), (89, 1), (9586636795431187993550464310953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP89
  · exact FacP29.primeP9586636795431187993550464310953

private theorem hprime_5382 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4993, 1), (2314059328920919, 1), (672566097580730959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4993
  · exact FacP19.primeP2314059328920919
  · exact FacP21.primeP672566097580730959

private theorem hprime_5383 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (659, 1), (2708171, 1), (3471311237, 1), (331450201525518877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP659
  · exact FacP6.primeP2708171
  · exact FacP12.primeP3471311237
  · exact FacP21.primeP331450201525518877

private theorem hprime_5384 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (211, 1), (783471231606406835112714299258903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP211
  · exact FacP30.primeP783471231606406835112714299258903

private theorem hprime_5385 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (213131, 1), (270953, 1), (66219481, 1), (3983449582489567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP213131
  · exact FacP4.primeP270953
  · exact FacP9.primeP66219481
  · exact FacP19.primeP3983449582489567

private theorem hprime_5386 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (107577919796147, 1), (6905334101615704760399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP18.primeP107577919796147
  · exact FacP24.primeP6905334101615704760399

private theorem hprime_5387 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (583397, 1), (21581244657790681733010626633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP5.primeP583397
  · exact FacP27.primeP21581244657790681733010626633

private theorem hprime_5388 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8058832671541, 1), (6317362298261196212297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP16.primeP8058832671541
  · exact FacP24.primeP6317362298261196212297

private theorem hprime_5389 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (349, 1), (27230669, 1), (153913283, 1), (13004811093422107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP349
  · exact FacP8.primeP27230669
  · exact FacP10.primeP153913283
  · exact FacP19.primeP13004811093422107

private theorem hprime_5390 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (907, 1), (80669, 1), (112979, 1), (5239789, 1), (179353648900456213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP907
  · exact FacP3.primeP80669
  · exact FacP3.primeP112979
  · exact FacP7.primeP5239789
  · exact FacP20.primeP179353648900456213

private theorem hprime_5391 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (97, 1), (21111817014017, 1), (57740022065902747031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP17.primeP21111817014017
  · exact FacP22.primeP57740022065902747031

private theorem hprime_5392 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (8203740321480593, 1), (1926225778113652759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP19.primeP8203740321480593
  · exact FacP21.primeP1926225778113652759

private theorem hprime_5393 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (742602416864383158360634528403148113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP742602416864383158360634528403148113

private theorem hprime_5394 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (727, 1), (21323, 1), (98843449, 1), (2319114102550314406763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP727
  · exact FacP1.primeP21323
  · exact FacP9.primeP98843449
  · exact FacP23.primeP2319114102550314406763

private theorem hprime_5395 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (20771, 1), (43591, 1), (4852210866731854896950327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP1.primeP20771
  · exact FacP2.primeP43591
  · exact FacP26.primeP4852210866731854896950327

private theorem hprime_5396 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (1237627, 1), (4800242459, 1), (5433562568294641091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1237627
  · exact FacP12.primeP4800242459
  · exact FacP22.primeP5433562568294641091

private theorem hprime_5397 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6782390286403, 1), (302661588566341719559577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP16.primeP6782390286403
  · exact FacP25.primeP302661588566341719559577

private theorem hprime_5398 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (15263, 1), (38872943, 1), (92133694408901172862297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP1.primeP15263
  · exact FacP9.primeP38872943
  · exact FacP24.primeP92133694408901172862297

private theorem hprime_5399 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1467804167, 1), (5290657896867895136176555633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP1467804167
  · exact FacP27.primeP5290657896867895136176555633

private theorem hprime_5400 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (415187, 1), (105171249076224122019910241101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP5.primeP415187
  · exact FacP28.primeP105171249076224122019910241101

private theorem hprime_5401 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (526824543618195365652571482315108283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP526824543618195365652571482315108283

private theorem hprime_5402 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (359, 1), (621969421, 1), (3324151130043682653590903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP359
  · exact FacP11.primeP621969421
  · exact FacP25.primeP3324151130043682653590903

private theorem hprime_5403 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (12473, 1), (6214865660413, 1), (9574727470632052147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP12473
  · exact FacP16.primeP6214865660413
  · exact FacP22.primeP9574727470632052147

private theorem hprime_5404 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (43, 1), (269, 1), (907, 1), (12157, 1), (548854879, 1), (2795819930381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP269
  · exact FacP0.primeP907
  · exact FacP1.primeP12157
  · exact FacP11.primeP548854879
  · exact FacP16.primeP2795819930381

private theorem hprime_5405 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (83, 1), (2293, 1), (1320077173, 1), (1237092150333768041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP83
  · exact FacP0.primeP2293
  · exact FacP11.primeP1320077173
  · exact FacP21.primeP1237092150333768041

private theorem hprime_5406 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7763229512126738786885445863028860507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP7763229512126738786885445863028860507

private theorem hprime_5407 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (47, 1), (53, 1), (12316425018221, 1), (3520782855385683779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP47
  · exact FacP0.primeP53
  · exact FacP16.primeP12316425018221
  · exact FacP21.primeP3520782855385683779

private theorem hprime_5408 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (1512817, 1), (491114053741, 1), (199713980770398487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1512817
  · exact FacP15.primeP491114053741
  · exact FacP20.primeP199713980770398487

private theorem hprime_5409 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47538503, 1), (139790937552778670656995990707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP47538503
  · exact FacP28.primeP139790937552778670656995990707

private theorem hprime_5410 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (20809, 1), (67061, 1), (16680311, 1), (1385682404552075831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP20809
  · exact FacP3.primeP67061
  · exact FacP8.primeP16680311
  · exact FacP21.primeP1385682404552075831

private theorem hprime_5411 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (1031, 1), (286932253, 1), (47305546883580156717937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP1031
  · exact FacP10.primeP286932253
  · exact FacP24.primeP47305546883580156717937

private theorem hprime_5412 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (25574833459536497109647120427312301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP30.primeP25574833459536497109647120427312301

private theorem hprime_5413 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (13337, 1), (71273513, 1), (2486027308072676063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP1.primeP13337
  · exact FacP9.primeP71273513
  · exact FacP21.primeP2486027308072676063

private theorem hprime_5414 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79, 1), (181, 1), (8573, 1), (43133, 1), (103474573, 1), (1635087813971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP0.primeP181
  · exact FacP0.primeP8573
  · exact FacP2.primeP43133
  · exact FacP9.primeP103474573
  · exact FacP15.primeP1635087813971

private theorem hprime_5415 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (6965184633677, 1), (106471335441638893049371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP16.primeP6965184633677
  · exact FacP24.primeP106471335441638893049371

private theorem hprime_5416 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (32262211, 1), (1681211711, 1), (34913097646555704101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP32262211
  · exact FacP11.primeP1681211711
  · exact FacP22.primeP34913097646555704101

private theorem hprime_5417 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (5462186503, 1), (11775288795807623128373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP12.primeP5462186503
  · exact FacP24.primeP11775288795807623128373

private theorem hprime_5418 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (331, 1), (2363027, 1), (90813691, 1), (442505283943610203, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP331
  · exact FacP6.primeP2363027
  · exact FacP9.primeP90813691
  · exact FacP21.primeP442505283943610203

private theorem hprime_5419 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (53, 1), (251, 1), (11146138976278928449071391540661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP251
  · exact FacP29.primeP11146138976278928449071391540661

private theorem hprime_5420 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2221, 1), (88069, 1), (2587252560558097727385028123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2221
  · exact FacP3.primeP88069
  · exact FacP27.primeP2587252560558097727385028123

private theorem hprime_5421 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (59, 1), (661291514839512953428358322276053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP30.primeP661291514839512953428358322276053

private theorem hprime_5422 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (15497, 1), (18913516140305222279548436270639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP15497
  · exact FacP29.primeP18913516140305222279548436270639

private theorem hprime_5423 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (151, 1), (18465012752990333, 1), (74910313337800337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP151
  · exact FacP20.primeP18465012752990333
  · exact FacP20.primeP74910313337800337

private theorem hprime_5424 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7757583857154337333913549488220766031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP7757583857154337333913549488220766031

private theorem hprime_5425 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23615745281371031, 1), (50567508874710388789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP20.primeP23615745281371031
  · exact FacP22.primeP50567508874710388789

private theorem hprime_5426 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (37, 1), (45523, 1), (2497377251683, 1), (141854724401853293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP37
  · exact FacP2.primeP45523
  · exact FacP16.primeP2497377251683
  · exact FacP20.primeP141854724401853293

private theorem hprime_5427 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (43, 1), (67, 1), (7297, 1), (23886307, 1), (39886299959879275849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP43
  · exact FacP0.primeP67
  · exact FacP0.primeP7297
  · exact FacP8.primeP23886307
  · exact FacP22.primeP39886299959879275849

private theorem hprime_5428 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (8717614650686941535248516139384473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP30.primeP8717614650686941535248516139384473

private theorem hprime_5429 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (229, 1), (137232852141655992221769328591963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP229
  · exact FacP29.primeP137232852141655992221769328591963

private theorem hprime_5430 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (15912769804803581, 1), (3196644885297084209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP20.primeP15912769804803581
  · exact FacP21.primeP3196644885297084209

private theorem hprime_5431 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31181, 1), (126832410151261, 1), (1960867180802833873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP31181
  · exact FacP18.primeP126832410151261
  · exact FacP21.primeP1960867180802833873

private theorem hprime_5432 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (60923, 1), (67589, 1), (1179750239, 1), (503518623650711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP60923
  · exact FacP3.primeP67589
  · exact FacP11.primeP1179750239
  · exact FacP18.primeP503518623650711

private theorem hprime_5433 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (193, 1), (439, 1), (1597, 1), (165593034619, 1), (2269997524437743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP193
  · exact FacP0.primeP439
  · exact FacP0.primeP1597
  · exact FacP14.primeP165593034619
  · exact FacP19.primeP2269997524437743

private theorem hprime_5434 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (4566442819, 1), (7175132057, 1), (13920149140779281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP12.primeP4566442819
  · exact FacP12.primeP7175132057
  · exact FacP19.primeP13920149140779281

private theorem hprime_5435 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (359, 1), (8431, 1), (3633324911, 1), (186492951616104823919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP359
  · exact FacP0.primeP8431
  · exact FacP12.primeP3633324911
  · exact FacP23.primeP186492951616104823919

private theorem hprime_5436 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (275449, 1), (2687607367676782584125804673883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP275449
  · exact FacP29.primeP2687607367676782584125804673883

private theorem hprime_5437 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (431, 1), (4799, 1), (13759, 1), (67809090931, 1), (76716483224057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP431
  · exact FacP0.primeP4799
  · exact FacP1.primeP13759
  · exact FacP14.primeP67809090931
  · exact FacP17.primeP76716483224057

private theorem hprime_5438 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (37, 1), (313, 1), (1245799, 1), (2457656653, 1), (94448112601387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP313
  · exact FacP6.primeP1245799
  · exact FacP12.primeP2457656653
  · exact FacP17.primeP94448112601387

private theorem hprime_5439 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3118697, 1), (13971441536413, 1), (13564196055975143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP3118697
  · exact FacP17.primeP13971441536413
  · exact FacP19.primeP13564196055975143

private theorem hprime_5440 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (269, 1), (3226819539257473387271859864729959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP269
  · exact FacP30.primeP3226819539257473387271859864729959

private theorem hprime_5441 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (12289, 1), (335117, 1), (4382868299337603550061819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP1.primeP12289
  · exact FacP4.primeP335117
  · exact FacP26.primeP4382868299337603550061819

private theorem hprime_5442 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (127, 1), (131, 1), (7182671, 1), (7015783553, 1), (11965005913193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP127
  · exact FacP0.primeP131
  · exact FacP7.primeP7182671
  · exact FacP12.primeP7015783553
  · exact FacP16.primeP11965005913193

private theorem hprime_5443 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (43, 1), (3441686383354170570193576816009003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP30.primeP3441686383354170570193576816009003

private theorem hprime_5444 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (9452704861, 1), (819735343128122125490588303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP9452704861
  · exact FacP27.primeP819735343128122125490588303

private theorem hprime_5445 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (307, 1), (32628799128575688554882376367333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP307
  · exact FacP29.primeP32628799128575688554882376367333

private theorem hprime_5446 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (193, 1), (91859326285016820728629640334241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP193
  · exact FacP29.primeP91859326285016820728629640334241

private theorem hprime_5447 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1171, 1), (36263, 1), (478434379, 1), (36412066754359817819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1171
  · exact FacP2.primeP36263
  · exact FacP11.primeP478434379
  · exact FacP22.primeP36412066754359817819

private theorem hprime_5448 : ∀ q e, (q, e) ∈ [(5, 1), (19, 1), (23, 1), (53, 1), (181, 1), (72099337841753, 1), (2390608412612129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP181
  · exact FacP17.primeP72099337841753
  · exact FacP19.primeP2390608412612129

private theorem hprime_5449 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (397, 1), (6740407, 1), (28880658253, 1), (100232952833545817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP397
  · exact FacP7.primeP6740407
  · exact FacP13.primeP28880658253
  · exact FacP20.primeP100232952833545817

private theorem hprime_5450 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (659, 1), (22853, 1), (3091514977, 1), (76181058598236679561, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP659
  · exact FacP1.primeP22853
  · exact FacP12.primeP3091514977
  · exact FacP22.primeP76181058598236679561

private theorem hprime_5451 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2137, 1), (11467, 1), (2394571, 1), (174278113, 1), (1950233672791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2137
  · exact FacP1.primeP11467
  · exact FacP6.primeP2394571
  · exact FacP10.primeP174278113
  · exact FacP16.primeP1950233672791

private theorem hprime_5452 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (257, 1), (375123612260611, 1), (1936209192743478529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP257
  · exact FacP18.primeP375123612260611
  · exact FacP21.primeP1936209192743478529

private theorem hprime_5453 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (67, 1), (2003, 1), (2441, 1), (8353, 1), (14220859057216283988287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP2003
  · exact FacP0.primeP2441
  · exact FacP0.primeP8353
  · exact FacP24.primeP14220859057216283988287

private theorem hprime_5454 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (263, 1), (29014457735339, 1), (20663524457826083671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP263
  · exact FacP17.primeP29014457735339
  · exact FacP22.primeP20663524457826083671

private theorem hprime_5455 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (17, 1), (15959, 1), (7539923355090038361160160861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP1.primeP15959
  · exact FacP27.primeP7539923355090038361160160861

private theorem hprime_5456 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (29567481685684660021914239031550529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP29567481685684660021914239031550529

private theorem hprime_5457 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (45144309221430410933255324153408297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP45144309221430410933255324153408297

private theorem hprime_5458 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (131, 1), (84649, 1), (48015759559, 1), (1835968592216477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP131
  · exact FacP3.primeP84649
  · exact FacP14.primeP48015759559
  · exact FacP19.primeP1835968592216477

private theorem hprime_5459 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (16462839353, 1), (215381248635084918487688887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP16462839353
  · exact FacP26.primeP215381248635084918487688887

private theorem hprime_5460 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (716618589191, 1), (830982193194457396854637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP15.primeP716618589191
  · exact FacP25.primeP830982193194457396854637

private theorem hprime_5461 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (233, 1), (691, 1), (75533, 1), (77854307, 1), (407660293, 1), (1531047883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP233
  · exact FacP0.primeP691
  · exact FacP3.primeP75533
  · exact FacP9.primeP77854307
  · exact FacP10.primeP407660293
  · exact FacP11.primeP1531047883

private theorem hprime_5462 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (251, 1), (347, 1), (6207468037, 1), (16076441977437326231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP251
  · exact FacP0.primeP347
  · exact FacP12.primeP6207468037
  · exact FacP22.primeP16076441977437326231

private theorem hprime_5463 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (90288763, 1), (8181770295721276188423643751, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP90288763
  · exact FacP27.primeP8181770295721276188423643751

private theorem hprime_5464 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (113, 2), (95153, 1), (33639668779, 1), (189356000771518967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP113
  · exact FacP3.primeP95153
  · exact FacP13.primeP33639668779
  · exact FacP20.primeP189356000771518967

private theorem hprime_5465 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1741, 1), (65717, 1), (1504429, 1), (191115027522702851297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1741
  · exact FacP2.primeP65717
  · exact FacP6.primeP1504429
  · exact FacP23.primeP191115027522702851297

private theorem hprime_5466 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (89141411, 1), (343021452581, 1), (253096868435612237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP89141411
  · exact FacP15.primeP343021452581
  · exact FacP21.primeP253096868435612237

private theorem hprime_5467 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (337, 1), (967, 1), (151201, 1), (24213137762098877967712819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP337
  · exact FacP0.primeP967
  · exact FacP3.primeP151201
  · exact FacP26.primeP24213137762098877967712819

private theorem hprime_5468 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (19, 1), (23, 1), (74827, 1), (57291629, 1), (10590044033, 1), (50352208061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP3.primeP74827
  · exact FacP9.primeP57291629
  · exact FacP13.primeP10590044033
  · exact FacP14.primeP50352208061

private theorem hprime_5469 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (469699683347661978194675735493661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP30.primeP469699683347661978194675735493661

private theorem hprime_5470 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1193, 1), (618758977930986706419201308281423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1193
  · exact FacP30.primeP618758977930986706419201308281423

private theorem hprime_5471 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (601, 1), (4591403292389, 1), (133328061002914367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP601
  · exact FacP16.primeP4591403292389
  · exact FacP20.primeP133328061002914367

private theorem hprime_5472 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (167, 1), (4419463073399366299070475589554407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP167
  · exact FacP30.primeP4419463073399366299070475589554407

private theorem hprime_5473 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (47, 1), (17052088201, 1), (1219378194165422927107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP13.primeP17052088201
  · exact FacP23.primeP1219378194165422927107

private theorem hprime_5474 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (733, 1), (6977, 1), (3694109, 1), (1096707617, 1), (531590399323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP733
  · exact FacP0.primeP6977
  · exact FacP7.primeP3694109
  · exact FacP11.primeP1096707617
  · exact FacP15.primeP531590399323

private theorem hprime_5475 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (16127, 1), (287248176376519, 1), (53857199887838653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP1.primeP16127
  · exact FacP18.primeP287248176376519
  · exact FacP20.primeP53857199887838653

private theorem hprime_5476 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (21126743671939571001887899738040879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP30.primeP21126743671939571001887899738040879

private theorem hprime_5477 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (823, 1), (896466722131824130084875098589923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP823
  · exact FacP30.primeP896466722131824130084875098589923

private theorem hprime_5478 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4951, 1), (240908260123522451986717591208663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4951
  · exact FacP29.primeP240908260123522451986717591208663

private theorem hprime_5479 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (514210913, 1), (791422518771815643027843587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP11.primeP514210913
  · exact FacP27.primeP791422518771815643027843587

private theorem hprime_5480 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (177783032893, 1), (225813988139, 1), (88247391571307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP14.primeP177783032893
  · exact FacP14.primeP225813988139
  · exact FacP17.primeP88247391571307

private theorem hprime_5481 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (12637, 1), (51061, 1), (131231, 1), (81792917, 1), (106490722404197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP12637
  · exact FacP2.primeP51061
  · exact FacP3.primeP131231
  · exact FacP9.primeP81792917
  · exact FacP17.primeP106490722404197

private theorem hprime_5482 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (59, 1), (146477, 1), (17067713909836305948391527041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP3.primeP146477
  · exact FacP27.primeP17067713909836305948391527041

private theorem hprime_5483 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (36131, 1), (102629634983, 1), (12336614504559808951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP2.primeP36131
  · exact FacP14.primeP102629634983
  · exact FacP22.primeP12336614504559808951

private theorem hprime_5484 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (405211, 1), (2480767, 1), (733565328318168028144487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP405211
  · exact FacP6.primeP2480767
  · exact FacP25.primeP733565328318168028144487

private theorem hprime_5485 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (108827269597, 1), (71035447501849112142589349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP14.primeP108827269597
  · exact FacP26.primeP71035447501849112142589349

private theorem hprime_5486 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (31394681258959553581375370798093083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP30.primeP31394681258959553581375370798093083

private theorem hprime_5487 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (3399173, 1), (91963933927, 1), (545000643757050227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP3399173
  · exact FacP14.primeP91963933927
  · exact FacP21.primeP545000643757050227

private theorem hprime_5488 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (71, 1), (195927665683512498606710284569823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP71
  · exact FacP29.primeP195927665683512498606710284569823

private theorem hprime_5489 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2438339, 1), (360079637, 1), (315500191693257490583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP2438339
  · exact FacP10.primeP360079637
  · exact FacP23.primeP315500191693257490583

private theorem hprime_5490 : ∀ q e, (q, e) ∈ [(7, 1), (13, 1), (17, 1), (23, 1), (191, 1), (3041, 1), (122502813719971479166008997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP191
  · exact FacP0.primeP3041
  · exact FacP26.primeP122502813719971479166008997

private theorem hprime_5491 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (572136317, 1), (465802995501978176865731431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP11.primeP572136317
  · exact FacP27.primeP465802995501978176865731431

private theorem hprime_5492 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3541674050809293798562217813376716381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP3541674050809293798562217813376716381

private theorem hprime_5493 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (617, 1), (727, 1), (346097688973, 1), (249821618992897283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP617
  · exact FacP0.primeP727
  · exact FacP15.primeP346097688973
  · exact FacP21.primeP249821618992897283

private theorem hprime_5494 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (151, 1), (187073, 1), (189813199, 1), (660430155546678318281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP151
  · exact FacP4.primeP187073
  · exact FacP10.primeP189813199
  · exact FacP23.primeP660430155546678318281

private theorem hprime_5495 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (107, 1), (1847, 1), (532482222385479969195708401591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP107
  · exact FacP0.primeP1847
  · exact FacP28.primeP532482222385479969195708401591

private theorem hprime_5496 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (736785482327626034018675257019330963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP736785482327626034018675257019330963

private theorem hprime_5497 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (59, 2), (36538988643457, 1), (1158457462072609187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP17.primeP36538988643457
  · exact FacP21.primeP1158457462072609187

private theorem hprime_5498 : ∀ q e, (q, e) ∈ [(7, 1), (13, 1), (17, 1), (23, 1), (191, 1), (16873567, 1), (23315122875103729499827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP191
  · exact FacP8.primeP16873567
  · exact FacP24.primeP23315122875103729499827

private theorem hprime_5499 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (84358060666918729591223223610468417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP84358060666918729591223223610468417

private theorem hprime_5500 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (295897478801893, 1), (171581675144792861197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP18.primeP295897478801893
  · exact FacP23.primeP171581675144792861197

private theorem hprime_5501 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (111820057, 1), (79451417018599, 1), (869510606548939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP111820057
  · exact FacP17.primeP79451417018599
  · exact FacP18.primeP869510606548939

private theorem hprime_5502 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (359, 1), (11083, 1), (1017023408981, 1), (182020975347348341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP359
  · exact FacP1.primeP11083
  · exact FacP15.primeP1017023408981
  · exact FacP20.primeP182020975347348341

private theorem hprime_5503 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (21835559, 1), (1466498403089114351165795497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP21835559
  · exact FacP27.primeP1466498403089114351165795497

private theorem hprime_5504 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (6961, 1), (19687, 1), (15850894724457920657447989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP6961
  · exact FacP1.primeP19687
  · exact FacP26.primeP15850894724457920657447989

private theorem hprime_5505 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (2265728226272569, 1), (65010081944852645479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP19.primeP2265728226272569
  · exact FacP22.primeP65010081944852645479

private theorem hprime_5506 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (28658093, 1), (420652657837, 1), (5993403342395519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP28658093
  · exact FacP15.primeP420652657837
  · exact FacP19.primeP5993403342395519

private theorem hprime_5507 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (1358303003, 1), (1438103346667566759553957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP11.primeP1358303003
  · exact FacP25.primeP1438103346667566759553957

private theorem hprime_5508 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (9221, 1), (951322831, 1), (24353765743, 1), (140029581319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP9221
  · exact FacP11.primeP951322831
  · exact FacP13.primeP24353765743
  · exact FacP14.primeP140029581319

private theorem hprime_5509 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (73, 1), (594595117, 1), (47766301439059794113459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP73
  · exact FacP11.primeP594595117
  · exact FacP24.primeP47766301439059794113459

private theorem hprime_5510 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (988951, 1), (66822111801328548717130407887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP5.primeP988951
  · exact FacP28.primeP66822111801328548717130407887

private theorem hprime_5511 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (491, 1), (23064044718632579708093206863323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP491
  · exact FacP29.primeP23064044718632579708093206863323

private theorem hprime_5512 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2309, 1), (65032903401037801068754538311609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2309
  · exact FacP29.primeP65032903401037801068754538311609

private theorem hprime_5513 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (229, 1), (916261938048187, 1), (3507757339283869241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP229
  · exact FacP18.primeP916261938048187
  · exact FacP21.primeP3507757339283869241

private theorem hprime_5514 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (9212491, 1), (3609518607883, 1), (232190077203720329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP9212491
  · exact FacP16.primeP3609518607883
  · exact FacP20.primeP232190077203720329

private theorem hprime_5515 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (122321, 1), (549001, 1), (438369236412327191706179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP122321
  · exact FacP5.primeP549001
  · exact FacP25.primeP438369236412327191706179

private theorem hprime_5516 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (491, 1), (19189987, 1), (819348368438277452150124557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP491
  · exact FacP8.primeP19189987
  · exact FacP27.primeP819348368438277452150124557

private theorem hprime_5517 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (57899, 1), (1633939332551, 1), (1832717374466217259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP57899
  · exact FacP15.primeP1633939332551
  · exact FacP21.primeP1832717374466217259

private theorem hprime_5518 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (735779539523349350740355766596658017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP735779539523349350740355766596658017

private theorem hprime_5519 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1698807796553059, 1), (1204653547911930688709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP19.primeP1698807796553059
  · exact FacP23.primeP1204653547911930688709

private theorem hprime_5520 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (30023509, 1), (1448121167, 1), (8660771321, 1), (20499060709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP30023509
  · exact FacP11.primeP1448121167
  · exact FacP13.primeP8660771321
  · exact FacP13.primeP20499060709

private theorem hprime_5521 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (541, 1), (1291, 1), (4045267, 1), (11106227098718400522793, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP541
  · exact FacP0.primeP1291
  · exact FacP7.primeP4045267
  · exact FacP24.primeP11106227098718400522793

private theorem hprime_5522 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (23, 1), (29, 1), (30363944407, 1), (24958764559181883363599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP13.primeP30363944407
  · exact FacP24.primeP24958764559181883363599

private theorem hprime_5523 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (7949, 1), (2192223223, 1), (109676598049, 1), (384776149309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP7949
  · exact FacP12.primeP2192223223
  · exact FacP14.primeP109676598049
  · exact FacP15.primeP384776149309

private theorem hprime_5524 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (409, 1), (2052899657, 1), (2436836521062813236058347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP409
  · exact FacP12.primeP2052899657
  · exact FacP25.primeP2436836521062813236058347

private theorem hprime_5525 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (709, 1), (10883090407960256901810664760536181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP709
  · exact FacP30.primeP10883090407960256901810664760536181

private theorem hprime_5526 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (17, 1), (23, 1), (29389, 1), (265787125151037030326517217, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP2.primeP29389
  · exact FacP27.primeP265787125151037030326517217

private theorem hprime_5527 : ∀ q e, (q, e) ∈ [(7, 1), (23, 1), (43, 1), (109, 1), (151, 1), (224338728407, 1), (708295026377803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP109
  · exact FacP0.primeP151
  · exact FacP14.primeP224338728407
  · exact FacP18.primeP708295026377803

private theorem hprime_5528 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (419, 1), (575583781181, 1), (60021027584012605703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP419
  · exact FacP15.primeP575583781181
  · exact FacP22.primeP60021027584012605703

private theorem hprime_5529 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (29, 1), (31057501615124879, 1), (324496767529924133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP20.primeP31057501615124879
  · exact FacP21.primeP324496767529924133

private theorem hprime_5530 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (4057, 1), (55870683587, 1), (249461966370982232377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP4057
  · exact FacP14.primeP55870683587
  · exact FacP23.primeP249461966370982232377

private theorem hprime_5531 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (593, 1), (1669, 1), (742642800897294056748068187241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP593
  · exact FacP0.primeP1669
  · exact FacP28.primeP742642800897294056748068187241

private theorem hprime_5532 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (23, 1), (29, 1), (1201, 1), (222116443763539265196215934833, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP1201
  · exact FacP28.primeP222116443763539265196215934833

private theorem hprime_5533 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (322951, 1), (326881, 1), (360853, 1), (1725560159, 1), (11179647971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP322951
  · exact FacP4.primeP326881
  · exact FacP4.primeP360853
  · exact FacP11.primeP1725560159
  · exact FacP13.primeP11179647971

private theorem hprime_5534 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (2591, 1), (114012324367, 1), (3304801281887401823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP2591
  · exact FacP14.primeP114012324367
  · exact FacP21.primeP3304801281887401823

private theorem hprime_5535 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (17, 1), (410087, 1), (17434057, 1), (232793020656425802523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP5.primeP410087
  · exact FacP8.primeP17434057
  · exact FacP23.primeP232793020656425802523

private theorem hprime_5536 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (195751, 1), (1134583, 1), (661696613731539655570793, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP195751
  · exact FacP6.primeP1134583
  · exact FacP25.primeP661696613731539655570793

private theorem hprime_5537 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (10917269541215772376788437827835471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP30.primeP10917269541215772376788437827835471

private theorem hprime_5538 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13388381, 1), (575968561927382401023790041541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP13388381
  · exact FacP28.primeP575968561927382401023790041541

private theorem hprime_5539 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (19, 1), (103, 1), (107, 1), (63905173823, 1), (261386367602813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP103
  · exact FacP0.primeP107
  · exact FacP14.primeP63905173823
  · exact FacP18.primeP261386367602813

private theorem hprime_5540 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (1889, 1), (5803361760615919089484005656759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP1889
  · exact FacP29.primeP5803361760615919089484005656759

private theorem hprime_5541 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (1289, 1), (2362666688579, 1), (4087556647030668607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP1289
  · exact FacP16.primeP2362666688579
  · exact FacP21.primeP4087556647030668607

private theorem hprime_5542 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (101, 1), (659, 1), (1367, 1), (8070857887671269376360419561, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP0.primeP659
  · exact FacP0.primeP1367
  · exact FacP27.primeP8070857887671269376360419561

private theorem hprime_5543 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (19921737537659668207468890789926597, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP19921737537659668207468890789926597

private theorem hprime_5544 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 2), (47, 1), (313, 1), (284404362211395662948317884097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP47
  · exact FacP0.primeP313
  · exact FacP28.primeP284404362211395662948317884097

private theorem hprime_5545 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (709, 1), (3701, 1), (2937516991702961276925584611961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP709
  · exact FacP0.primeP3701
  · exact FacP29.primeP2937516991702961276925584611961

private theorem hprime_5546 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (331, 1), (14821, 1), (1153858327, 1), (129688030182173904691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP331
  · exact FacP1.primeP14821
  · exact FacP11.primeP1153858327
  · exact FacP23.primeP129688030182173904691

private theorem hprime_5547 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (89, 1), (10273, 1), (42249888051296079754107589661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP1.primeP10273
  · exact FacP28.primeP42249888051296079754107589661

private theorem hprime_5548 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (6714837838946423504171351202096017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP30.primeP6714837838946423504171351202096017

private theorem hprime_5549 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (859, 1), (971, 1), (1429, 1), (20357, 1), (20810273376325936844791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP859
  · exact FacP0.primeP971
  · exact FacP0.primeP1429
  · exact FacP1.primeP20357
  · exact FacP24.primeP20810273376325936844791

private theorem hprime_5550 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (131, 1), (331, 1), (165373007, 1), (1939430923, 1), (52763888607679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP131
  · exact FacP0.primeP331
  · exact FacP10.primeP165373007
  · exact FacP12.primeP1939430923
  · exact FacP17.primeP52763888607679

private theorem hprime_5551 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (38303, 1), (732029, 1), (2796772246409, 1), (9356450499059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP38303
  · exact FacP5.primeP732029
  · exact FacP16.primeP2796772246409
  · exact FacP16.primeP9356450499059

private theorem hprime_5552 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1187, 1), (5670839, 1), (1144514239966929400622257913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1187
  · exact FacP7.primeP5670839
  · exact FacP27.primeP1144514239966929400622257913

private theorem hprime_5553 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (647, 1), (3331, 1), (76897721, 1), (2955335917, 1), (565248392509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP647
  · exact FacP0.primeP3331
  · exact FacP9.primeP76897721
  · exact FacP12.primeP2955335917
  · exact FacP15.primeP565248392509

private theorem hprime_5554 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 2), (66449, 1), (561313, 1), (50298183748015593461257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP3.primeP66449
  · exact FacP5.primeP561313
  · exact FacP24.primeP50298183748015593461257

private theorem hprime_5555 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (1283, 1), (3719, 1), (4877, 1), (123517, 1), (13430462093404618771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP1283
  · exact FacP0.primeP3719
  · exact FacP0.primeP4877
  · exact FacP3.primeP123517
  · exact FacP22.primeP13430462093404618771

private theorem hprime_5556 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (373, 1), (521, 1), (102841447, 1), (4276288573, 1), (37372984543673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP373
  · exact FacP0.primeP521
  · exact FacP9.primeP102841447
  · exact FacP12.primeP4276288573
  · exact FacP17.primeP37372984543673

private theorem hprime_5557 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (97, 1), (12073, 1), (18133, 1), (88657, 1), (15581939493341200223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP1.primeP12073
  · exact FacP1.primeP18133
  · exact FacP3.primeP88657
  · exact FacP22.primeP15581939493341200223

private theorem hprime_5558 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (2390863756507276545769209754642267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP30.primeP2390863756507276545769209754642267

private theorem hprime_5559 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (57139, 1), (451657, 1), (968831, 1), (5865371353863882877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP57139
  · exact FacP5.primeP451657
  · exact FacP5.primeP968831
  · exact FacP22.primeP5865371353863882877

private theorem hprime_5560 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (79, 2), (503, 1), (434418331668263, 1), (1498794375297239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP79
  · exact FacP0.primeP503
  · exact FacP18.primeP434418331668263
  · exact FacP19.primeP1498794375297239

private theorem hprime_5561 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (173, 1), (293005287295329213391953865104947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP173
  · exact FacP29.primeP293005287295329213391953865104947

private theorem hprime_5562 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (15550326378486481, 1), (495194547482845956563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP20.primeP15550326378486481
  · exact FacP23.primeP495194547482845956563

private theorem hprime_5563 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (647, 1), (30803, 1), (2829486012962715301564980659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP647
  · exact FacP2.primeP30803
  · exact FacP27.primeP2829486012962715301564980659

private theorem hprime_5564 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (80683, 1), (128351, 1), (2178571, 1), (2086101218732108363, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP80683
  · exact FacP3.primeP128351
  · exact FacP6.primeP2178571
  · exact FacP21.primeP2086101218732108363

private theorem hprime_5565 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (37, 1), (2879, 1), (10457, 1), (81006332969489348287891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP2879
  · exact FacP1.primeP10457
  · exact FacP24.primeP81006332969489348287891

private theorem hprime_5566 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (809, 1), (633379, 1), (38996159, 1), (1090388517047387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP809
  · exact FacP5.primeP633379
  · exact FacP9.primeP38996159
  · exact FacP18.primeP1090388517047387

private theorem hprime_5567 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (84629, 1), (205981, 1), (1326857117, 1), (332871692649673097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP84629
  · exact FacP4.primeP205981
  · exact FacP11.primeP1326857117
  · exact FacP21.primeP332871692649673097

private theorem hprime_5568 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1783543, 1), (4654109, 1), (255170791, 1), (346023517231339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1783543
  · exact FacP7.primeP4654109
  · exact FacP10.primeP255170791
  · exact FacP18.primeP346023517231339

private theorem hprime_5569 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (293, 1), (857, 1), (12071, 1), (300109, 1), (11057824483508476109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP293
  · exact FacP0.primeP857
  · exact FacP1.primeP12071
  · exact FacP4.primeP300109
  · exact FacP22.primeP11057824483508476109

private theorem hprime_5570 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (2113, 1), (5175960007388875910197300630169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP2113
  · exact FacP29.primeP5175960007388875910197300630169

private theorem hprime_5571 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (9241, 1), (14071, 1), (10568149, 1), (5601915569799044412341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP9241
  · exact FacP1.primeP14071
  · exact FacP8.primeP10568149
  · exact FacP24.primeP5601915569799044412341

private theorem hprime_5572 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (47, 1), (57204273277, 1), (1531498758803453443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP47
  · exact FacP14.primeP57204273277
  · exact FacP21.primeP1531498758803453443

private theorem hprime_5573 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (281, 1), (941, 1), (4793, 1), (7757, 1), (17467, 1), (11900572168790387473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP281
  · exact FacP0.primeP941
  · exact FacP0.primeP4793
  · exact FacP0.primeP7757
  · exact FacP1.primeP17467
  · exact FacP22.primeP11900572168790387473

private theorem hprime_5574 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (173, 1), (6947, 1), (8369, 1), (2511912406299724990833827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP173
  · exact FacP0.primeP6947
  · exact FacP0.primeP8369
  · exact FacP25.primeP2511912406299724990833827

private theorem hprime_5575 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (95971846183, 1), (94126248105202373686387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP14.primeP95971846183
  · exact FacP24.primeP94126248105202373686387

private theorem hprime_5576 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (353, 1), (43633, 1), (278887043377, 1), (102864053813621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP353
  · exact FacP2.primeP43633
  · exact FacP15.primeP278887043377
  · exact FacP17.primeP102864053813621

private theorem hprime_5577 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (349, 1), (18223, 1), (8113068143, 1), (346317687359880529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP349
  · exact FacP1.primeP18223
  · exact FacP13.primeP8113068143
  · exact FacP21.primeP346317687359880529

private theorem hprime_5578 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (21063451307, 1), (34777504228156533276755479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP13.primeP21063451307
  · exact FacP26.primeP34777504228156533276755479

private theorem hprime_5579 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (197, 1), (39726047232271, 1), (4855514358603000397, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP197
  · exact FacP17.primeP39726047232271
  · exact FacP22.primeP4855514358603000397

private theorem hprime_5580 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (89, 1), (229, 1), (28971789894042980088698550449327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP0.primeP229
  · exact FacP29.primeP28971789894042980088698550449327

private theorem hprime_5581 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7694814062117179107665455598563740727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP7694814062117179107665455598563740727

private theorem hprime_5582 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (103, 1), (58823992767497, 1), (116565128263672827787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP103
  · exact FacP17.primeP58823992767497
  · exact FacP23.primeP116565128263672827787

private theorem hprime_5583 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (191, 1), (223, 1), (383, 1), (2387569, 1), (328427243, 1), (46270053692557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP191
  · exact FacP0.primeP223
  · exact FacP0.primeP383
  · exact FacP6.primeP2387569
  · exact FacP10.primeP328427243
  · exact FacP17.primeP46270053692557

private theorem hprime_5584 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (6443863, 1), (1367611441621586340140124113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP7.primeP6443863
  · exact FacP27.primeP1367611441621586340140124113

private theorem hprime_5585 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (23, 1), (29, 1), (353, 1), (397, 1), (509, 1), (9311, 1), (931800673, 1), (2096785883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP353
  · exact FacP0.primeP397
  · exact FacP0.primeP509
  · exact FacP0.primeP9311
  · exact FacP11.primeP931800673
  · exact FacP12.primeP2096785883

private theorem hprime_5586 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43649, 1), (3170437, 1), (5288936691439596074840809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP43649
  · exact FacP7.primeP3170437
  · exact FacP26.primeP5288936691439596074840809

private theorem hprime_5587 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (3581, 1), (60668294677, 1), (673720716974939786231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP3581
  · exact FacP14.primeP60668294677
  · exact FacP23.primeP673720716974939786231

private theorem hprime_5588 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (37, 1), (41, 1), (275808079897382602615739372527, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP37
  · exact FacP0.primeP41
  · exact FacP28.primeP275808079897382602615739372527

private theorem hprime_5589 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (167, 1), (513972280321, 1), (55691858800677802567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP167
  · exact FacP15.primeP513972280321
  · exact FacP22.primeP55691858800677802567

private theorem hprime_5590 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (509, 1), (222253507123831, 1), (31205368174620299683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP509
  · exact FacP18.primeP222253507123831
  · exact FacP22.primeP31205368174620299683

private theorem hprime_5591 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (647651, 1), (11549652712932545337544952221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP5.primeP647651
  · exact FacP27.primeP11549652712932545337544952221

private theorem hprime_5592 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (631366139627, 1), (12181202904205423938701881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP15.primeP631366139627
  · exact FacP26.primeP12181202904205423938701881

private theorem hprime_5593 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (101, 1), (7243647164107240064605365578645569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP30.primeP7243647164107240064605365578645569

private theorem hprime_5594 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (495150106553, 1), (2924099707138745489069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP15.primeP495150106553
  · exact FacP24.primeP2924099707138745489069

private theorem hprime_5595 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (571, 1), (28285342187, 1), (5668435318337983129709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP571
  · exact FacP13.primeP28285342187
  · exact FacP24.primeP5668435318337983129709

private theorem hprime_5596 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (227, 1), (599, 1), (72287220771131, 1), (74419738116130073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP227
  · exact FacP0.primeP599
  · exact FacP17.primeP72287220771131
  · exact FacP20.primeP74419738116130073

private theorem hprime_5597 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (6435493, 1), (8176381275670134025638257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP6435493
  · exact FacP26.primeP8176381275670134025638257

private theorem hprime_5598 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (181, 1), (1861, 1), (10477791704481243661476172100351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP181
  · exact FacP0.primeP1861
  · exact FacP29.primeP10477791704481243661476172100351

private theorem hprime_5599 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (16283615729137, 1), (23335230549577053198979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP17.primeP16283615729137
  · exact FacP24.primeP23335230549577053198979

def facTablePart_13 : List BandCFacEntry := [
  { C := 125067215, D := 65691648, P := 44148427187, Q := 42026100480, lo := 816290, hi := 1632576, k := 6764181207875, N0 := 30487229678894740130281605801521038525, pe := [(5, 2), (7, 1), (13, 2), (23, 1), (167, 1), (125353, 1), (2140987688691561858337699, 1)], hprime := hprime_5200, heq := rfl },
  { C := 125067215, D := 65691648, P := 196734638579, Q := 187277106240, lo := 816305, hi := 1632607, k := 30142046279555, N0 := 605409391565381567411377184443549214845, pe := [(5, 1), (7, 1), (23, 1), (397, 1), (136949, 1), (13473751, 1), (1026633387724911910943, 1)], hprime := hprime_5201, heq := rfl },
  { C := 125067215, D := 65691648, P := 132394545947, Q := 126030004800, lo := 816371, hi := 1632740, k := 20282738993195, N0 := 274174890793477373903318140872554190805, pe := [(5, 1), (7, 1), (211, 1), (59720132274368987, 1), (621665002061920039, 1)], hprime := hprime_5202, heq := rfl },
  { C := 125067215, D := 65691648, P := 121993205599, Q := 116128555200, lo := 8164668, hi := 16329334, k := 1868704602415, N0 := 232786771973211929008979658990408869585, pe := [(5, 1), (7, 1), (37, 1), (167, 1), (173, 1), (30013, 1), (822459343291, 1), (252058941700771, 1)], hprime := hprime_5203, heq := rfl },
  { C := 125067215, D := 65691648, P := 11653770259, Q := 11093544000, lo := 816760, hi := 1633518, k := 1784498065315, N0 := 2124322232367919663071549427595374685, pe := [(5, 1), (7, 1), (23, 1), (100417391, 1), (213069289, 1), (123337381436074783, 1)], hprime := hprime_5204, heq := rfl },
  { C := 125067215, D := 65691648, P := 2279608979, Q := 2170022400, lo := 816888, hi := 1633774, k := 349013306915, N0 := 81284587780097865239642700413637085, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (19997, 1), (810156559, 1), (479441006005138703, 1)], hprime := hprime_5205, heq := rfl },
  { C := 125067215, D := 65691648, P := 67919139539, Q := 64654094400, lo := 817183, hi := 1634362, k := 10394828028515, N0 := 72155898681085879880480440183784195485, pe := [(5, 1), (7, 1), (9773707, 1), (2573654420221, 1), (81958546748341793, 1)], hprime := hprime_5206, heq := rfl },
  { C := 125067215, D := 65691648, P := 89417598763, Q := 85119068160, lo := 817605, hi := 1635207, k := 13678033600315, N0 := 125064339970547285599210916499224690885, pe := [(5, 1), (7, 1), (2162258094629, 1), (1652562598876269551578859, 1)], hprime := hprime_5207, heq := rfl },
  { C := 125067215, D := 65691648, P := 51786769253, Q := 49297248000, lo := 817612, hi := 1635222, k := 7921649067605, N0 := 41949339351043794470828459994987092395, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (15374167, 1), (315622920277393252427099753, 1)], hprime := hprime_5208, heq := rfl },
  { C := 125067215, D := 65691648, P := 196673265023, Q := 187218682560, lo := 818111, hi := 1636219, k := 30066126996815, N0 := 605031720477339670903407446862627486385, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (433889, 1), (444131, 1), (1339752361, 1), (13172728221683, 1)], hprime := hprime_5209, heq := rfl },
  { C := 125067215, D := 65691648, P := 132367155979, Q := 126003931200, lo := 818158, hi := 1636314, k := 20234249106715, N0 := 274061458428575542679751667309075565285, pe := [(5, 1), (7, 1), (31, 1), (141204367, 1), (2887474663, 1), (619515128100523201, 1)], hprime := hprime_5210, heq := rfl },
  { C := 125067215, D := 65691648, P := 196669855381, Q := 187215436800, lo := 818211, hi := 1636420, k := 30061909258885, N0 := 605010742205340529298021522858552053115, pe := [(5, 1), (7, 1), (23, 1), (359, 1), (25309, 1), (20664618761, 1), (4002859748036041973, 1)], hprime := hprime_5211, heq := rfl },
  { C := 125067215, D := 65691648, P := 10693520657, Q := 10179456000, lo := 818664, hi := 1637325, k := 1633651015745, N0 := 1788664609203363508226081498887864255, pe := [(5, 1), (7, 1), (163, 1), (3701, 1), (2356128687373, 1), (35954658908862007, 1)], hprime := hprime_5212, heq := rfl },
  { C := 125067215, D := 65691648, P := 132356884741, Q := 125994153600, lo := 818831, hi := 1637659, k := 20216065399285, N0 := 274018927342500059174097941001097864715, pe := [(5, 1), (7, 1), (17, 1), (127, 1), (881, 1), (4116081513851798992787785530631, 1)], hprime := hprime_5213, heq := rfl },
  { C := 125067215, D := 65691648, P := 89407264057, Q := 85109230080, lo := 819096, hi := 1638190, k := 13651554152425, N0 := 125035431993646865419521558413850365975, pe := [(5, 2), (7, 1), (41, 1), (660503, 1), (1865492247569, 1), (14143045886086471, 1)], hprime := hprime_5214, heq := rfl },
  { C := 125067215, D := 65691648, P := 121989781853, Q := 116125296000, lo := 8191007, hi := 16382011, k := 1862643366605, N0 := 232773705717867252837000003072708953395, pe := [(5, 1), (7, 1), (10567, 1), (16619, 1), (2780801, 1), (13618816555142472042389, 1)], hprime := hprime_5215, heq := rfl },
  { C := 125067215, D := 65691648, P := 196639168603, Q := 187186224960, lo := 819118, hi := 1638233, k := 30023949617515, N0 := 604821954123679135799817445113337345685, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (145109, 1), (4291099957, 1), (22766318991258328853, 1)], hprime := hprime_5216, heq := rfl },
  { C := 125067215, D := 65691648, P := 196628939677, Q := 187176487680, lo := 819421, hi := 1638838, k := 30011296403725, N0 := 604759031309657690347190447848184786675, pe := [(5, 2), (7, 1), (13, 2), (23, 1), (47, 1), (331, 1), (1753974553, 1), (32582217124265842703, 1)], hprime := hprime_5217, heq := rfl },
  { C := 125067215, D := 65691648, P := 196618710751, Q := 187166750400, lo := 819724, hi := 1639444, k := 29998643189935, N0 := 604696111768902421084617298241325066065, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (1993, 1), (12016387, 1), (488123032609, 1), (3382027919453, 1)], hprime := hprime_5218, heq := rfl },
  { C := 125067215, D := 65691648, P := 196611891467, Q := 187160258880, lo := 819926, hi := 1639849, k := 29990207714075, N0 := 604654167226880117237376224980247940325, pe := [(5, 2), (7, 1), (23, 1), (43, 1), (577, 1), (4127, 1), (701507, 1), (1316804299, 1), (1588214597273, 1)], hprime := hprime_5219, heq := rfl },
  { C := 125067215, D := 65691648, P := 6775179767, Q := 6449479680, lo := 820078, hi := 1640154, k := 1033260386375, N0 := 718007752653230123324113423440132025, pe := [(5, 2), (7, 1), (23, 1), (59, 1), (3023508801571660694069326975219, 1)], hprime := hprime_5220, heq := rfl },
  { C := 125067215, D := 65691648, P := 196601662541, Q := 187150521600, lo := 820229, hi := 1640456, k := 29977554500285, N0 := 604591253141568474958226154803876283715, pe := [(5, 1), (7, 1), (23, 1), (167, 1), (1597, 1), (9439, 1), (298344891588692527785274283, 1)], hprime := hprime_5221, heq := rfl },
  { C := 125067215, D := 65691648, P := 196598252899, Q := 187147275840, lo := 820330, hi := 1640658, k := 29973336762355, N0 := 604570282507190411129632542002484140045, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (1737314780029459, 1), (8156362727927067847, 1)], hprime := hprime_5222, heq := rfl },
  { C := 125067215, D := 65691648, P := 33654384773, Q := 32036497920, lo := 8205929, hi := 16411855, k := 512929227125, N0 := 17716189724960045508224855193139355275, pe := [(5, 2), (7, 1), (221455357, 1), (457136694403443786466113289, 1)], hprime := hprime_5223, heq := rfl },
  { C := 125067215, D := 65691648, P := 174517411307, Q := 166127734080, lo := 8207683, hi := 16415362, k := 2659265927675, N0 := 476392083162078666630886438594623710725, pe := [(5, 2), (7, 1), (23, 1), (308561191, 1), (383581231156679135073735179, 1)], hprime := hprime_5224, heq := rfl },
  { C := 125067215, D := 65691648, P := 196581204689, Q := 187131047040, lo := 820837, hi := 1641671, k := 29952248072705, N0 := 604465434790743718970087557426011485695, pe := [(5, 1), (7, 1), (23, 1), (7206743, 1), (49874261236747, 1), (2089104095875919, 1)], hprime := hprime_5225, heq := rfl },
  { C := 125067215, D := 65691648, P := 89393484449, Q := 85096112640, lo := 821094, hi := 1642184, k := 13616248221905, N0 := 124996893222103466276106527561412808495, pe := [(5, 1), (7, 1), (313, 1), (19438098192101, 1), (586993193336937486889, 1)], hprime := hprime_5226, heq := rfl },
  { C := 125067215, D := 65691648, P := 196570975763, Q := 187121309760, lo := 821141, hi := 1642279, k := 29939594858915, N0 := 604402530525230605261099030224518344285, pe := [(5, 1), (7, 1), (23, 3), (818802018929, 1), (1733388123991533120857, 1)], hprime := hprime_5227, heq := rfl },
  { C := 125067215, D := 65691648, P := 196567566121, Q := 187118064000, lo := 821242, hi := 1642482, k := 29935377120985, N0 := 604381563164118717622559265081419039015, pe := [(5, 1), (7, 1), (23, 1), (750784550514433189593241323082508123, 1)], hprime := hprime_5228, heq := rfl },
  { C := 125067215, D := 65691648, P := 67901809249, Q := 64637596800, lo := 821555, hi := 1643107, k := 10336869381265, N0 := 72119080221049223465627360424092666735, pe := [(5, 1), (7, 2), (79, 1), (829, 1), (1436909, 1), (16703809021, 1), (187265464489097, 1)], hprime := hprime_5229, heq := rfl },
  { C := 125067215, D := 65691648, P := 132312376043, Q := 125951784000, lo := 821758, hi := 1643514, k := 20137269333755, N0 := 273834664107646972051483607784466346245, pe := [(5, 1), (7, 1), (47, 1), (6607, 1), (7481, 1), (63067, 1), (151253, 1), (353063148415600393, 1)], hprime := hprime_5230, heq := rfl },
  { C := 125067215, D := 65691648, P := 13102856413, Q := 12472968816, lo := 821905, hi := 1643807, k := 1993832497741, N0 := 2685464713807782420065921953428307379, pe := [(7, 1), (17, 1), (23, 1), (131, 1), (317, 1), (7741, 1), (71197761839, 1), (42869723860279, 1)], hprime := hprime_5231, heq := rfl },
  { C := 125067215, D := 65691648, P := 34365931573, Q := 32713873920, lo := 822151, hi := 1644299, k := 5227822361125, N0 := 18473267900030050758430424775272781275, pe := [(5, 2), (7, 1), (13, 2), (29, 2), (742716341192258974329373809317, 1)], hprime := hprime_5232, heq := rfl },
  { C := 125067215, D := 65691648, P := 7964177447, Q := 7581319200, lo := 822196, hi := 1644389, k := 1211461983095, N0 := 992131736170941420452525930286752905, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (367809509, 1), (312019252087162857370321, 1)], hprime := hprime_5233, heq := rfl },
  { C := 125067215, D := 65691648, P := 22781561809, Q := 21686394240, lo := 822335, hi := 1644668, k := 3464804623105, N0 := 8118101456504038147740105479925079295, pe := [(5, 1), (7, 1), (231945755900115375649717299426430837, 1)], hprime := hprime_5234, heq := rfl },
  { C := 125067215, D := 65691648, P := 196530060059, Q := 187082360640, lo := 822360, hi := 1644718, k := 29888982003755, N0 := 604150946195839912325683398001474162645, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (2048631199, 1), (1261426140181, 1), (4922343975209, 1)], hprime := hprime_5235, heq := rfl },
  { C := 125067215, D := 65691648, P := 89383149743, Q := 85086274560, lo := 822598, hi := 1645194, k := 13589768774015, N0 := 124967993041688787740673339368130797185, pe := [(5, 1), (7, 1), (28619, 1), (31397, 1), (15588701, 1), (9453185039, 1), (26964977183, 1)], hprime := hprime_5236, heq := rfl },
  { C := 125067215, D := 65691648, P := 44137880921, Q := 42016060800, lo := 822678, hi := 1645354, k := 6710049291785, N0 := 30472665425980777417368829293020660215, pe := [(5, 1), (7, 2), (124378226228492969050485017522533307, 1)], hprime := hprime_5237, heq := rfl },
  { C := 125067215, D := 65691648, P := 24343699693, Q := 23173436160, lo := 823100, hi := 1646198, k := 3698946518365, N0 := 9269592648335935373912970051567964835, pe := [(5, 1), (7, 1), (41, 1), (43, 1), (345881, 1), (1731721, 1), (5366447, 1), (46735707210821, 1)], hprime := hprime_5238, heq := rfl },
  { C := 125067215, D := 65691648, P := 132291833567, Q := 125932228800, lo := 823117, hi := 1646232, k := 20100901918895, N0 := 273749640440349570878617890576045025105, pe := [(5, 1), (7, 1), (7821418298295702025103368302172715003, 1)], hprime := hprime_5239, heq := rfl },
  { C := 125067215, D := 65691648, P := 10690696987, Q := 10176768000, lo := 823365, hi := 1646727, k := 1623894346795, N0 := 1787720112323673037016345546675893205, pe := [(5, 1), (7, 2), (101, 1), (72245710742520631926302103320909, 1)], hprime := hprime_5240, heq := rfl },
  { C := 125067215, D := 65691648, P := 196495963639, Q := 187049903040, lo := 823380, hi := 1646756, k := 29846804624455, N0 := 603941332594600932757939620305849813945, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (34687, 1), (1663752725454094504791858765479, 1)], hprime := hprime_5241, heq := rfl },
  { C := 125067215, D := 65691648, P := 28380962641, Q := 27016617600, lo := 823456, hi := 1646910, k := 4310530694785, N0 := 12599164014529542396014337295025529215, pe := [(5, 1), (7, 1), (17, 1), (97, 1), (587, 1), (190633, 1), (3491347, 1), (70780763, 1), (7894208471, 1)], hprime := hprime_5242, heq := rfl },
  { C := 125067215, D := 65691648, P := 51772792189, Q := 49283942400, lo := 823747, hi := 1647491, k := 7860534166765, N0 := 41926698071292601653554857280914537235, pe := [(5, 1), (7, 1), (16573, 1), (4810629648079, 1), (15025175822031484363, 1)], hprime := hprime_5243, heq := rfl },
  { C := 125067215, D := 65691648, P := 196478915429, Q := 187033674240, lo := 823890, hi := 1647777, k := 29825715934805, N0 := 603836539432590510432625430034257799595, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (722273, 1), (15500557772739743884670679269, 1)], hprime := hprime_5244, heq := rfl },
  { C := 125067215, D := 65691648, P := 32073319321, Q := 30531473280, lo := 824023, hi := 1648044, k := 4867979169865, N0 := 16090713472066666614144138115267473335, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (50599, 1), (37587176951, 1), (256338549164870483, 1)], hprime := hprime_5245, heq := rfl },
  { C := 125067215, D := 65691648, P := 2161078963, Q := 2057190400, lo := 824142, hi := 1648280, k := 327954060355, N0 := 73051435851416928338965079249267645, pe := [(5, 1), (17, 1), (36992689127, 1), (23232392057927432180431, 1)], hprime := hprime_5246, heq := rfl },
  { C := 125067215, D := 65691648, P := 132274714837, Q := 125915932800, lo := 824254, hi := 1648504, k := 20070595739845, N0 := 273678797468872908573202628366238564155, pe := [(5, 1), (7, 1), (7819394213396368816377217953321101833, 1)], hprime := hprime_5247, heq := rfl },
  { C := 125067215, D := 65691648, P := 121982934361, Q := 116118777600, lo := 8244202, hi := 16488402, k := 1850520894985, N0 := 232747574307316573802710455106095809015, pe := [(5, 1), (7, 1), (3515801, 1), (352222108413907, 1), (5370023933931047, 1)], hprime := hprime_5248, heq := rfl },
  { C := 125067215, D := 65691648, P := 132271291091, Q := 125912673600, lo := 824481, hi := 1648959, k := 20064534504035, N0 := 273664629974716249421789339793063959965, pe := [(5, 1), (7, 1), (1632698265548280037, 1), (4788998428453235027, 1)], hprime := hprime_5249, heq := rfl },
  { C := 125067215, D := 65691648, P := 196458457577, Q := 187014199680, lo := 824504, hi := 1649005, k := 29800409507225, N0 := 603710799640153983005779176455421123175, pe := [(5, 2), (7, 1), (23, 1), (29, 1), (53, 1), (149407319, 1), (653156600479807901941369, 1)], hprime := hprime_5250, heq := rfl },
  { C := 125067215, D := 65691648, P := 24921840283, Q := 23723784000, lo := 824876, hi := 1649749, k := 3778642442155, N0 := 9715109534590555880998967336795637845, pe := [(5, 1), (7, 1), (277574558131158739457113352479875367, 1)], hprime := hprime_5251, heq := rfl },
  { C := 125067215, D := 65691648, P := 132264443599, Q := 125906155200, lo := 824937, hi := 1649871, k := 20052412032415, N0 := 273636296086541604428632526515501439585, pe := [(5, 1), (7, 1), (103, 1), (139439369293687, 1), (544356012890021212171, 1)], hprime := hprime_5252, heq := rfl },
  { C := 125067215, D := 65691648, P := 132261019853, Q := 125902896000, lo := 825165, hi := 1650327, k := 20046350796605, N0 := 273622129692523618586889001811113523395, pe := [(5, 1), (7, 1), (31, 1), (5009677, 1), (116763671, 1), (431125801279012161661, 1)], hprime := hprime_5253, heq := rfl },
  { C := 125067215, D := 65691648, P := 7767335659, Q := 7393932000, lo := 8252219, hi := 16504434, k := 117718552315, N0 := 943693920541344330276753076961767685, pe := [(5, 1), (7, 2), (13, 1), (37, 1), (541, 1), (66137, 1), (223809357325589472137069, 1)], hprime := hprime_5254, heq := rfl },
  { C := 125067215, D := 65691648, P := 196434590083, Q := 186991479360, lo := 825221, hi := 1650440, k := 29770885341715, N0 := 603564119763823702857508554885925461485, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (461, 1), (30803, 1), (92767, 1), (930847, 1), (25944019, 1), (351762647, 1)], hprime := hprime_5255, heq := rfl },
  { C := 125067215, D := 65691648, P := 196414132231, Q := 186972004800, lo := 825837, hi := 1651672, k := 29745578914135, N0 := 603438408339694035744462314345626717865, pe := [(5, 1), (7, 1), (23, 2), (41, 1), (283, 1), (2808917220113714041262165845697, 1)], hprime := hprime_5256, heq := rfl },
  { C := 125067215, D := 65691648, P := 174503772739, Q := 166114751040, lo := 8259441, hi := 16518879, k := 2642394975955, N0 := 476317625448976387878224011500234502445, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (67, 1), (5711, 1), (6619, 1), (2040707107, 1), (1940388711210791, 1)], hprime := hprime_5257, heq := rfl },
  { C := 125067215, D := 65691648, P := 196397084021, Q := 186955776000, lo := 826352, hi := 1652700, k := 29724490224485, N0 := 603333658821232629286532759517939215515, pe := [(5, 1), (7, 1), (23, 1), (2269, 1), (6502356014719, 1), (50799148661382794293, 1)], hprime := hprime_5258, heq := rfl },
  { C := 125067215, D := 65691648, P := 132240477377, Q := 125883340800, lo := 826536, hi := 1653070, k := 20009983381745, N0 := 273537139029386416704116200666292842255, pe := [(5, 1), (7, 1), (17, 1), (9091, 1), (62216197, 1), (812800974564142986184027, 1)], hprime := hprime_5259, heq := rfl },
  { C := 125067215, D := 65691648, P := 51765803657, Q := 49277289600, lo := 826850, hi := 1653697, k := 7829976716345, N0 := 41915379723315146171763392613714291655, pe := [(5, 1), (7, 1), (313, 1), (119569, 1), (31999443523392983492764145189, 1)], hprime := hprime_5260, heq := rfl },
  { C := 125067215, D := 65691648, P := 9695835349, Q := 9229731840, lo := 827094, hi := 1654185, k := 1466137361605, N0 := 1470476021257461188305077093460820795, pe := [(5, 1), (7, 3), (19, 1), (2857627879, 1), (72929885447, 1), (216535454579, 1)], hprime := hprime_5261, heq := rfl },
  { C := 125067215, D := 65691648, P := 10688438051, Q := 10174617600, lo := 827167, hi := 1654331, k := 1616089011635, N0 := 1786964694412888764824479725285452365, pe := [(5, 1), (7, 1), (82561, 1), (28623779, 1), (72298854029, 1), (298823397689, 1)], hprime := hprime_5262, heq := rfl },
  { C := 125067215, D := 65691648, P := 132230206139, Q := 125873563200, lo := 827224, hi := 1654445, k := 19991799674315, N0 := 273494648648441845656243737503422597685, pe := [(5, 1), (7, 1), (1789, 1), (26153, 1), (7478359765337, 1), (22332769330288979, 1)], hprime := hprime_5263, heq := rfl },
  { C := 125067215, D := 65691648, P := 196366397243, Q := 186926564160, lo := 827279, hi := 1654555, k := 29686530583115, N0 := 603145132600865330992636494436151580085, pe := [(5, 1), (7, 1), (23, 1), (19507978124749669, 1), (38407291987680313213, 1)], hprime := hprime_5264, heq := rfl },
  { C := 125067215, D := 65691648, P := 132223358647, Q := 125867044800, lo := 827683, hi := 1655363, k := 19979677202695, N0 := 273466323561376587140445035176153581305, pe := [(5, 1), (7, 1), (109, 1), (33863, 1), (190249, 1), (472921, 1), (276368159, 1), (85130442679, 1)], hprime := hprime_5265, heq := rfl },
  { C := 125067215, D := 65691648, P := 132219934901, Q := 125863785600, lo := 827913, hi := 1655822, k := 19973615966885, N0 := 273452161567913294537380565946912417115, pe := [(5, 1), (7, 1), (389, 1), (6211963, 1), (3233217008308316280423073327, 1)], hprime := hprime_5266, heq := rfl },
  { C := 125067215, D := 65691648, P := 89345255821, Q := 85050201600, lo := 828166, hi := 1656330, k := 13492677465085, N0 := 124862054300616019139690938930435238915, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (127, 1), (229, 1), (65981, 1), (7526748100369155926517449, 1)], hprime := hprime_5267, heq := rfl },
  { C := 125067215, D := 65691648, P := 32069747483, Q := 30528072960, lo := 828256, hi := 1656509, k := 4842561206315, N0 := 16087129694470486921234664259032188885, pe := [(5, 1), (7, 1), (23, 1), (5147, 1), (105811547, 1), (36694033281682291285273, 1)], hprime := hprime_5268, heq := rfl },
  { C := 125067215, D := 65691648, P := 196332300823, Q := 186894106560, lo := 828312, hi := 1656621, k := 29644353203815, N0 := 602935693573822414894431258516145279385, pe := [(5, 1), (7, 1), (23, 1), (739, 1), (827, 1), (6517213, 1), (188045632581453687021913, 1)], hprime := hprime_5269, heq := rfl },
  { C := 125067215, D := 65691648, P := 84577511453, Q := 80511567360, lo := 8284512, hi := 16569020, k := 1276825505165, N0 := 111891427826439746021980954667017106035, pe := [(5, 1), (7, 1), (1979, 1), (202751, 1), (3373696313887, 1), (2361641575556387, 1)], hprime := hprime_5270, heq := rfl },
  { C := 125067215, D := 65691648, P := 89341810919, Q := 85046922240, lo := 828677, hi := 1657350, k := 13483850982455, N0 := 124852425733540394931467028989684095945, pe := [(5, 1), (7, 3), (1039, 1), (461443, 1), (7991453, 1), (19000870623093606283, 1)], hprime := hprime_5271, heq := rfl },
  { C := 125067215, D := 65691648, P := 20641008307, Q := 19648742400, lo := 828733, hi := 1657463, k := 3115018595395, N0 := 6664219598455273148651739945408156605, pe := [(5, 1), (7, 1), (190406274241579232818621141297375903, 1)], hprime := hprime_5272, heq := rfl },
  { C := 125067215, D := 65691648, P := 196315252613, Q := 186877877760, lo := 828830, hi := 1657657, k := 29623264514165, N0 := 602830987698910024303886339132362289035, pe := [(5, 1), (7, 1), (23, 1), (1583, 1), (366259, 1), (1291607231759077946550477371, 1)], hprime := hprime_5273, heq := rfl },
  { C := 125067215, D := 65691648, P := 65104700443, Q := 61974884160, lo := 8288815, hi := 16577626, k := 982343715115, N0 := 66299720951896989129767016766624528085, pe := [(5, 1), (7, 1), (389, 1), (1302161648719, 1), (3739634472202798041941, 1)], hprime := hprime_5274, heq := rfl },
  { C := 125067215, D := 65691648, P := 196311842971, Q := 186874632000, lo := 828933, hi := 1657864, k := 29619046776235, N0 := 602810047615016271582461971141703303765, pe := [(5, 1), (7, 1), (23, 1), (661, 1), (1132877998919416791013920130691693, 1)], hprime := hprime_5275, heq := rfl },
  { C := 125067215, D := 65691648, P := 15216877309, Q := 14485363200, lo := 829275, hi := 1658547, k := 2294939782765, N0 := 3621917550844490955856641752694649235, pe := [(5, 1), (7, 1), (23, 1), (11831, 1), (851580427, 1), (446576179732219682371, 1)], hprime := hprime_5276, heq := rfl },
  { C := 125067215, D := 65691648, P := 67870614727, Q := 64607901120, lo := 829550, hi := 1659096, k := 10232543816215, N0 := 72052830670751623686169363337142097385, pe := [(5, 1), (7, 1), (67, 1), (467, 1), (36739, 1), (159754209359, 1), (11210156569749799, 1)], hprime := hprime_5277, heq := rfl },
  { C := 125067215, D := 65691648, P := 50147958499, Q := 47737166400, lo := 8296922, hi := 16593840, k := 755926944115, N0 := 39336301684055105900936208677566559885, pe := [(5, 1), (7, 1), (59, 1), (283, 1), (11261, 1), (883251137213, 1), (6767462700416591, 1)], hprime := hprime_5278, heq := rfl },
  { C := 125067215, D := 65691648, P := 196281156193, Q := 186845420160, lo := 829867, hi := 1659732, k := 29581087134865, N0 := 602621603226303378039911897517236628335, pe := [(5, 1), (7, 1), (23, 1), (502602196580597, 1), (1489444873043547696151, 1)], hprime := hprime_5279, heq := rfl },
  { C := 125067215, D := 65691648, P := 7139555869, Q := 6796339200, lo := 829890, hi := 1659777, k := 1075957268365, N0 := 797314889275236615558990969844203635, pe := [(5, 1), (7, 1), (43, 1), (164108629939, 1), (3228211308957507549793, 1)], hprime := hprime_5280, heq := rfl },
  { C := 125067215, D := 65691648, P := 42956699129, Q := 40891616640, lo := 8300148, hi := 16600293, k := 647274689705, N0 := 28863488155289692786455211587519908695, pe := [(5, 1), (7, 2), (31, 1), (1031, 1), (4389997, 1), (2688988387, 1), (312254870310709, 1)], hprime := hprime_5281, heq := rfl },
  { C := 125067215, D := 65691648, P := 10686743849, Q := 10173004800, lo := 830043, hi := 1660082, k := 1610235010265, N0 := 1786398235742365288466535407797117735, pe := [(5, 1), (7, 2), (59, 1), (313, 1), (22922161, 1), (17225041979522837136169, 1)], hprime := hprime_5282, heq := rfl },
  { C := 125067215, D := 65691648, P := 196270927267, Q := 186835682880, lo := 830179, hi := 1660356, k := 29568433921075, N0 := 602558794976598099239169568292333413325, pe := [(5, 2), (7, 1), (23, 1), (12253, 1), (12217746547081598964262666428601, 1)], hprime := hprime_5283, heq := rfl },
  { C := 125067215, D := 65691648, P := 196264107983, Q := 186829191360, lo := 830387, hi := 1660772, k := 29559998445215, N0 := 602516924628609122366482375285893957985, pe := [(5, 1), (7, 1), (23, 1), (307, 1), (7007347, 1), (347921583123242942646372613, 1)], hprime := hprime_5284, heq := rfl },
  { C := 125067215, D := 65691648, P := 67867148669, Q := 64604601600, lo := 830448, hi := 1660893, k := 10220952086765, N0 := 72045471488795412739823041952916969235, pe := [(5, 1), (7, 1), (107, 1), (42491, 1), (54270323, 1), (8342486401057523581171, 1)], hprime := hprime_5285, heq := rfl },
  { C := 125067215, D := 65691648, P := 20269015307, Q := 19294632000, lo := 830593, hi := 1661183, k := 3052028211995, N0 := 6426178463834458310737411502227148005, pe := [(5, 1), (7, 1), (67, 1), (73, 1), (757, 1), (4273, 1), (5302997431, 1), (2188451297477303, 1)], hprime := hprime_5286, heq := rfl },
  { C := 125067215, D := 65691648, P := 132178849949, Q := 125824675200, lo := 830680, hi := 1661358, k := 19900881137165, N0 := 273282246249959289352020795784472334835, pe := [(5, 1), (7, 1), (3194974943, 1), (5613960457363, 1), (435317943227509, 1)], hprime := hprime_5287, heq := rfl },
  { C := 125067215, D := 65691648, P := 196253879057, Q := 186819454080, lo := 830700, hi := 1661396, k := 29547345231425, N0 := 602454121834347470549163125491478806975, pe := [(5, 2), (7, 1), (23, 1), (149678042691763346720288975277386039, 1)], hprime := hprime_5288, heq := rfl },
  { C := 125067215, D := 65691648, P := 73149911, Q := 69633408, lo := 831056, hi := 1662110, k := 11008484903, N0 := 83698000846826451290792469715417, pe := [(13, 1), (37, 1), (21767, 1), (20825839, 1), (235743019, 1), (1628283731, 1)], hprime := hprime_5289, heq := rfl },
  { C := 125067215, D := 65691648, P := 11572383127, Q := 11016069120, lo := 831157, hi := 1662310, k := 1741342538215, N0 := 2094754284977297713686660820947535385, pe := [(5, 1), (7, 1), (239, 1), (43543, 1), (192931, 1), (29808956915785572934553, 1)], hprime := hprime_5290, heq := rfl },
  { C := 125067215, D := 65691648, P := 89324586409, Q := 85030525440, lo := 831237, hi := 1662472, k := 13439718569305, N0 := 124804288467080660779101886351708605095, pe := [(5, 1), (7, 1), (43, 1), (109, 1), (601, 1), (21023, 1), (12036847, 1), (5002471328722672811, 1)], hprime := hprime_5291, heq := rfl },
  { C := 125067215, D := 65691648, P := 196223192279, Q := 186790242240, lo := 831638, hi := 1663273, k := 29509385590055, N0 := 602265733091159572237528462057990384345, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (3296233, 1), (4829214686049670625530032179, 1)], hprime := hprime_5292, heq := rfl },
  { C := 125067215, D := 65691648, P := 132158307473, Q := 125805120000, lo := 832072, hi := 1664141, k := 19864513722305, N0 := 273197308393478406333396660341412677695, pe := [(5, 1), (7, 1), (91136559821, 1), (85647707111193918032777737, 1)], hprime := hprime_5293, heq := rfl },
  { C := 125067215, D := 65691648, P := 24918204977, Q := 23720323200, lo := 832180, hi := 1664358, k := 3744928738145, N0 := 9712275385301031351995239634889757855, pe := [(5, 1), (7, 2), (23, 1), (59791, 1), (120977560620817, 1), (238279361373259, 1)], hprime := hprime_5294, heq := rfl },
  { C := 125067215, D := 65691648, P := 67860216553, Q := 64598002560, lo := 832251, hi := 1664499, k := 10197768627865, N0 := 72030754252395770931286472826395007335, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (93637, 1), (983149, 1), (1334719649, 1), (44427480101269, 1)], hprime := hprime_5295, heq := rfl },
  { C := 125067215, D := 65691648, P := 10861192453, Q := 10339056000, lo := 8326829, hi := 16653655, k := 163132847605, N0 := 1845193978298026279537510929582672395, pe := [(5, 1), (7, 1), (13, 1), (83, 1), (4339, 1), (4817, 1), (10024591, 1), (280454023, 1), (831491677, 1)], hprime := hprime_5296, heq := rfl },
  { C := 125067215, D := 65691648, P := 196189095859, Q := 186757784640, lo := 832684, hi := 1665365, k := 29467208210755, N0 := 602056446816538211675169450191649875645, pe := [(5, 1), (7, 1), (23, 1), (251, 1), (26717, 1), (111526973995773213084523369367, 1)], hprime := hprime_5297, heq := rfl },
  { C := 125067215, D := 65691648, P := 89314251703, Q := 85020687360, lo := 832782, hi := 1665561, k := 13413239121415, N0 := 124775410562339529798686326421547489785, pe := [(5, 1), (7, 1), (1823, 1), (16007, 1), (17467, 1), (146167091419, 1), (47851595659267, 1)], hprime := hprime_5298, heq := rfl },
  { C := 125067215, D := 65691648, P := 132141188743, Q := 125788824000, lo := 833235, hi := 1666467, k := 19834207543255, N0 := 273126536931015509156516049602740936745, pe := [(5, 1), (7, 1), (7803615340886157404471887131506883907, 1)], hprime := hprime_5299, heq := rfl },
  { C := 125067215, D := 65691648, P := 196168638007, Q := 186738310080, lo := 833313, hi := 1666622, k := 29441901783175, N0 := 601930892509185001684707897249407375225, pe := [(5, 2), (7, 1), (23, 1), (2347, 1), (9353867, 1), (544658071, 1), (12506981991218111, 1)], hprime := hprime_5300, heq := rfl },
  { C := 125067215, D := 65691648, P := 196158409081, Q := 186728572800, lo := 833627, hi := 1667252, k := 29429248569385, N0 := 601868120265407660974557892265725382615, pe := [(5, 1), (7, 1), (23, 1), (17060807, 1), (43823381930248913496511296349, 1)], hprime := hprime_5301, heq := rfl },
  { C := 125067215, D := 65691648, P := 12661106147, Q := 12052454400, lo := 833708, hi := 1667413, k := 1899337031795, N0 := 2507441322100988812694602635700920205, pe := [(5, 1), (7, 1), (4733, 1), (15136526649367594172796490511611, 1)], hprime := hprime_5302, heq := rfl },
  { C := 125067215, D := 65691648, P := 196151589797, Q := 186722081280, lo := 833837, hi := 1667672, k := 29420813093525, N0 := 601826273921370642828932248753433408875, pe := [(5, 3), (7, 1), (17, 1), (23, 1), (1481, 1), (118897, 1), (44978177, 1), (222105099002606447, 1)], hprime := hprime_5303, heq := rfl },
  { C := 125067215, D := 65691648, P := 121969239377, Q := 116105740800, lo := 8352711, hi := 16705420, k := 1826275951745, N0 := 232695315886769908972810414648016272255, pe := [(5, 1), (7, 1), (2017, 1), (15937, 1), (61631, 1), (797507, 1), (22172261, 1), (189785673541, 1)], hprime := hprime_5304, heq := rfl },
  { C := 125067215, D := 65691648, P := 132106951283, Q := 125756232000, lo := 835573, hi := 1671143, k := 19773595185155, N0 := 272985021509556547544498924845064654845, pe := [(5, 1), (7, 1), (149013762628601747, 1), (52341286506331965061, 1)], hprime := hprime_5305, heq := rfl },
  { C := 125067215, D := 65691648, P := 196090216241, Q := 186663657600, lo := 835733, hi := 1671463, k := 29344893810785, N0 := 601449722290361003319378410308662413215, pe := [(5, 1), (7, 1), (23, 1), (661, 1), (719, 1), (70722961, 1), (85910563, 1), (258741503894099, 1)], hprime := hprime_5306, heq := rfl },
  { C := 125067215, D := 65691648, P := 196086806599, Q := 186660411840, lo := 835839, hi := 1671675, k := 29340676072855, N0 := 601428806210419209325015591812150909545, pe := [(5, 1), (7, 1), (23, 1), (12617257, 1), (59213863160109753331790593517, 1)], hprime := hprime_5307, heq := rfl },
  { C := 125067215, D := 65691648, P := 132100103791, Q := 125749713600, lo := 836042, hi := 1672081, k := 19761472713535, N0 := 272956722825819448460774555368676150465, pe := [(5, 1), (7, 1), (29, 1), (268922879631349210306181827949434631, 1)], hprime := hprime_5308, heq := rfl },
  { C := 125067215, D := 65691648, P := 196076577673, Q := 186650674560, lo := 836156, hi := 1672309, k := 29328022859065, N0 := 601366060152771278135296368094811624135, pe := [(5, 1), (7, 1), (23, 1), (1373, 1), (544092195222658166263562465195959, 1)], hprime := hprime_5309, heq := rfl },
  { C := 125067215, D := 65691648, P := 89290137389, Q := 84997731840, lo := 836410, hi := 1672817, k := 13351453743005, N0 := 124708041778753126918143636404658743395, pe := [(5, 1), (7, 1), (3563086907964375054804103897275964097, 1)], hprime := hprime_5310, heq := rfl },
  { C := 125067215, D := 65691648, P := 10436200147, Q := 9934505280, lo := 836552, hi := 1673101, k := 1560247922275, N0 := 1703618220325702109603488067807220125, pe := [(5, 3), (7, 1), (263, 1), (2423, 1), (19260719, 1), (178909781, 1), (886642370293, 1)], hprime := hprime_5311, heq := rfl },
  { C := 125067215, D := 65691648, P := 196056119821, Q := 186631200000, lo := 836791, hi := 1673578, k := 29302716431485, N0 := 601240577857273944326019463635011568515, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (683, 1), (82171, 1), (1904537, 1), (12289457, 1), (10727910682043, 1)], hprime := hprime_5312, heq := rfl },
  { C := 125067215, D := 65691648, P := 196049300537, Q := 186624708480, lo := 837002, hi := 1674002, k := 29294280955625, N0 := 601198753335011434114086137844671850775, pe := [(5, 2), (7, 1), (23, 1), (37, 1), (3187, 1), (81017, 1), (85361, 1), (183160890941093260457, 1)], hprime := hprime_5313, heq := rfl },
  { C := 125067215, D := 65691648, P := 7960047899, Q := 7577388000, lo := 837635, hi := 1675267, k := 1188516316715, N0 := 991103109690664423386900979363363285, pe := [(5, 1), (7, 2), (13, 1), (29803, 1), (2379331, 1), (12457641113, 1), (352256277229, 1)], hprime := hprime_5314, heq := rfl },
  { C := 125067215, D := 65691648, P := 18341513303, Q := 17459789760, lo := 837675, hi := 1675347, k := 2738444187815, N0 := 5262084367392596080878013498776471385, pe := [(5, 1), (7, 1), (61, 1), (2464676518685056712355041451417551, 1)], hprime := hprime_5315, heq := rfl },
  { C := 125067215, D := 65691648, P := 132076137569, Q := 125726899200, lo := 837689, hi := 1675375, k := 19719044062865, N0 := 272857688984195671419271782823576609135, pe := [(5, 1), (7, 1), (61, 1), (252592986857013343, 1), (505960984252783607, 1)], hprime := hprime_5316, heq := rfl },
  { C := 125067215, D := 65691648, P := 10682225977, Q := 10168704000, lo := 837814, hi := 1675625, k := 1594624339945, N0 := 1784888118292669163186495526532780055, pe := [(5, 1), (7, 1), (13, 1), (97, 1), (220624087, 1), (183305266220605204966039, 1)], hprime := hprime_5317, heq := rfl },
  { C := 125067215, D := 65691648, P := 44113272967, Q := 41992634880, lo := 837994, hi := 1675984, k := 6583741487575, N0 := 30438695701049569889608312763873846825, pe := [(5, 2), (7, 2), (953, 1), (47733313297, 1), (546229899290137227097, 1)], hprime := hprime_5318, heq := rfl },
  { C := 125067215, D := 65691648, P := 196008384833, Q := 186585759360, lo := 838276, hi := 1676549, k := 29243668100465, N0 := 600947836751920683949655427913366702735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (3329650381, 1), (637457504237, 1), (27055008281207, 1)], hprime := hprime_5319, heq := rfl },
  { C := 125067215, D := 65691648, P := 195998155907, Q := 186576022080, lo := 838595, hi := 1677187, k := 29231014886675, N0 := 600885115789313436883682369576272511725, pe := [(5, 2), (7, 1), (23, 1), (13687, 1), (15661, 1), (3678967, 1), (189309283897054952441, 1)], hprime := hprime_5320, heq := rfl },
  { C := 125067215, D := 65691648, P := 13094162071, Q := 12464692128, lo := 838780, hi := 1677557, k := 1952423291623, N0 := 2681901974256713933913496307663164697, pe := [(7, 1), (17, 1), (23, 1), (31, 1), (31608683562845049723779229762551, 1)], hprime := hprime_5321, heq := rfl },
  { C := 125067215, D := 65691648, P := 89272912879, Q := 84981335040, lo := 839022, hi := 1678041, k := 13307321329855, N0 := 124659932356885327209550529095584372545, pe := [(5, 1), (7, 1), (581113151, 1), (6129120201332126609713301237, 1)], hprime := hprime_5322, heq := rfl },
  { C := 125067215, D := 65691648, P := 132055595093, Q := 125707344000, lo := 839106, hi := 1678209, k := 19682676648005, N0 := 272772817136035186980833479507718231995, pe := [(5, 1), (7, 1), (19, 1), (829, 1), (494794556601458749976570157917807, 1)], hprime := hprime_5323, heq := rfl },
  { C := 125067215, D := 65691648, P := 89269467977, Q := 84978055680, lo := 839546, hi := 1679090, k := 13298494847225, N0 := 124650311586295444645582789046925543175, pe := [(5, 2), (7, 2), (683, 1), (35060776683949, 1), (4249277008548904769, 1)], hprime := hprime_5324, heq := rfl },
  { C := 125067215, D := 65691648, P := 132048747601, Q := 125700825600, lo := 839580, hi := 1679156, k := 19670554176385, N0 := 272744529453684820993806748719196607615, pe := [(5, 1), (7, 1), (31, 1), (59, 1), (613, 1), (197709553, 1), (35154924532679049341069, 1)], hprime := hprime_5325, heq := rfl },
  { C := 125067215, D := 65691648, P := 20637309533, Q := 19645221120, lo := 839911, hi := 1679820, k := 3073009150925, N0 := 6661831310301054570047017798860903475, pe := [(5, 2), (7, 1), (29, 1), (53, 1), (3617, 1), (1966031, 1), (3482914753789066672723, 1)], hprime := hprime_5326, heq := rfl },
  { C := 125067215, D := 65691648, P := 195953830561, Q := 186533827200, lo := 839981, hi := 1679959, k := 29176184293585, N0 := 600613362775757846682865800833581594415, pe := [(5, 1), (7, 1), (23, 1), (173, 1), (313, 1), (1671723105473, 1), (8242222312511566439, 1)], hprime := hprime_5327, heq := rfl },
  { C := 125067215, D := 65691648, P := 1028016007, Q := 978596640, lo := 840078, hi := 1680154, k := 153046814935, N0 := 16530547167984854508345042854932265, pe := [(5, 1), (7, 1), (23, 1), (44454495961, 1), (461929457494713394493, 1)], hprime := hprime_5328, heq := rfl },
  { C := 125067215, D := 65691648, P := 28370162503, Q := 27006336000, lo := 840162, hi := 1680320, k := 4223215816855, N0 := 12589576522037546368639915358869303145, pe := [(5, 1), (7, 2), (17, 1), (3022707448268318455855922054950613, 1)], hprime := hprime_5329, heq := rfl },
  { C := 125067215, D := 65691648, P := 22774234781, Q := 21679418880, lo := 840210, hi := 1680417, k := 3390003223565, N0 := 8112880183032365583834783134505755635, pe := [(5, 1), (7, 1), (37, 1), (101, 1), (842587, 1), (427859104207, 1), (172055431859317, 1)], hprime := hprime_5330, heq := rfl },
  { C := 125067215, D := 65691648, P := 67829022031, Q := 64568306880, lo := 840467, hi := 1680930, k := 10093443062815, N0 := 71964545292558254181447126848863036385, pe := [(5, 1), (7, 2), (113, 1), (419, 1), (887, 1), (24977, 1), (280024571387221614642841, 1)], hprime := hprime_5331, heq := rfl },
  { C := 125067215, D := 65691648, P := 174466266677, Q := 166079047680, lo := 8405245, hi := 16810486, k := 2595999858725, N0 := 476112896742885069717229273858348531675, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (41, 1), (5743, 1), (642374371, 1), (60157506985852290403, 1)], hprime := hprime_5332, heq := rfl },
  { C := 125067215, D := 65691648, P := 34348142903, Q := 32696939520, lo := 840680, hi := 1681358, k := 5109950032775, N0 := 18454147899331493671839105805369365625, pe := [(5, 5), (7, 1), (89, 1), (173, 1), (661, 1), (1277, 1), (43481, 1), (1492856093016575999, 1)], hprime := hprime_5333, heq := rfl },
  { C := 125067215, D := 65691648, P := 13093196033, Q := 12463772496, lo := 840699, hi := 1681395, k := 1947822268721, N0 := 2681506260286110330302147022383406799, pe := [(7, 1), (17, 1), (23, 1), (38640421109, 1), (72967519879, 1), (347482215557, 1)], hprime := hprime_5334, heq := rfl },
  { C := 125067215, D := 65691648, P := 51734355263, Q := 49247352000, lo := 841119, hi := 1682236, k := 7692468189455, N0 := 41864466065576259150175829302460450545, pe := [(5, 1), (7, 1), (29, 1), (139, 1), (197, 1), (7499, 1), (4232897381, 1), (47452313882396039, 1)], hprime := hprime_5335, heq := rfl },
  { C := 125067215, D := 65691648, P := 10264887551, Q := 9771417600, lo := 8413476, hi := 16826949, k := 152588669135, N0 := 1648144942348150250639160003505794865, pe := [(5, 1), (7, 1), (71, 1), (599, 1), (6659, 1), (11243, 1), (402089, 1), (36781443464349187, 1)], hprime := hprime_5336, heq := rfl },
  { C := 125067215, D := 65691648, P := 195906095573, Q := 186488386560, lo := 841480, hi := 1682956, k := 29117135962565, N0 := 600320774422826141842347989165602520635, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (39249478550037668639578162089938053, 1)], hprime := hprime_5337, heq := rfl },
  { C := 125067215, D := 65691648, P := 195885637721, Q := 186468912000, lo := 842124, hi := 1684244, k := 29091829534985, N0 := 600195401236201347701532673315563745015, pe := [(5, 1), (7, 1), (23, 1), (9391968524644631, 1), (79385311759224819533, 1)], hprime := hprime_5338, heq := rfl },
  { C := 125067215, D := 65691648, P := 89252243467, Q := 84961658880, lo := 842179, hi := 1684356, k := 13254362434075, N0 := 124602213302264418714498495869411620325, pe := [(5, 2), (7, 1), (17, 1), (47, 1), (233, 1), (264643, 1), (14451888314447970427215439, 1)], hprime := hprime_5339, heq := rfl },
  { C := 125067215, D := 65691648, P := 20265309481, Q := 19291104000, lo := 842289, hi := 1684576, k := 3009097018585, N0 := 6423828748244695115114546649158341415, pe := [(5, 1), (7, 1), (109, 1), (5815413341, 1), (289546836232567908267701, 1)], hprime := hprime_5340, heq := rfl },
  { C := 125067215, D := 65691648, P := 29198465741, Q := 27794820480, lo := 842609, hi := 1685216, k := 4333890920765, N0 := 13335445747330763210869479315424714435, pe := [(5, 1), (7, 2), (17, 1), (41129873, 1), (90574259, 1), (859469308937496877, 1)], hprime := hprime_5341, heq := rfl },
  { C := 125067215, D := 65691648, P := 195865179869, Q := 186449437440, lo := 842769, hi := 1685534, k := 29066523107405, N0 := 600070041142641258320932748098696322995, pe := [(5, 1), (7, 1), (23, 2), (29, 1), (2833, 1), (394487872126825339670658856069, 1)], hprime := hprime_5342, heq := rfl },
  { C := 125067215, D := 65691648, P := 195854950943, Q := 186439700160, lo := 843092, hi := 1686180, k := 29053869893615, N0 := 600007366005760477915713556977701869585, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (2822713, 1), (6440359666992808912137382109, 1)], hprime := hprime_5343, heq := rfl },
  { C := 125067215, D := 65691648, P := 67818623857, Q := 64558408320, lo := 843243, hi := 1686483, k := 10058667874465, N0 := 71942482404355762436437120041255479135, pe := [(5, 1), (7, 1), (4051, 1), (161071, 1), (3150197458068355822906662841, 1)], hprime := hprime_5344, heq := rfl },
  { C := 125067215, D := 65691648, P := 1267812947, Q := 1206865920, lo := 843517, hi := 1687030, k := 187977439715, N0 := 25141885141391179830116686842553885, pe := [(5, 1), (13, 1), (2013619, 1), (192091072315308749914508591, 1)], hprime := hprime_5345, heq := rfl },
  { C := 125067215, D := 65691648, P := 131987120173, Q := 125642160000, lo := 843868, hi := 1687734, k := 19561451931805, N0 := 272490006320851925690752003749703268195, pe := [(5, 1), (7, 1), (7785428752024340734021485821420093377, 1)], hprime := hprime_5346, heq := rfl },
  { C := 125067215, D := 65691648, P := 195814035239, Q := 186400751040, lo := 844387, hi := 1688770, k := 29003257038455, N0 := 599756698190899118195375269076652439945, pe := [(5, 1), (7, 1), (23, 1), (2100167, 1), (146492363, 1), (2421644630543002459369, 1)], hprime := hprime_5347, heq := rfl },
  { C := 125067215, D := 65691648, P := 13091263957, Q := 12461933232, lo := 844565, hi := 1689127, k := 1938620222917, N0 := 2680714919932612193322800590373712443, pe := [(7, 1), (17, 2), (23, 1), (29, 1), (191, 1), (311, 1), (18253, 1), (1832318239449752288891, 1)], hprime := hprime_5348, heq := rfl },
  { C := 125067215, D := 65691648, P := 131973425189, Q := 125629123200, lo := 844828, hi := 1689653, k := 19537206988565, N0 := 272433461760034046387451930498687283435, pe := [(5, 1), (7, 1), (24977, 1), (311639235822710089153394758033033, 1)], hprime := hprime_5349, heq := rfl },
  { C := 125067215, D := 65691648, P := 195793577387, Q := 186381276480, lo := 845036, hi := 1690068, k := 28977950610875, N0 := 599631383923065495475529211075884755525, pe := [(5, 2), (7, 1), (23, 1), (67, 1), (2223533452945454697230107392512783, 1)], hprime := hprime_5350, heq := rfl },
  { C := 125067215, D := 65691648, P := 8660947297, Q := 8244593280, lo := 845190, hi := 1690377, k := 1281608283025, N0 := 1173324836435128950151575965703179375, pe := [(5, 4), (7, 1), (22147, 1), (1711120181, 1), (7076928165478060663, 1)], hprime := hprime_5351, heq := rfl },
  { C := 125067215, D := 65691648, P := 6772582171, Q := 6447006720, lo := 845573, hi := 1691144, k := 1001722125355, N0 := 717457265152792807797950588107711445, pe := [(5, 1), (7, 1), (23, 1), (1952498020256873, 1), (456467177847440713, 1)], hprime := hprime_5352, heq := rfl },
  { C := 125067215, D := 65691648, P := 195769709893, Q := 186358556160, lo := 845794, hi := 1691586, k := 28948426445365, N0 := 599485200492105270818758817680802917835, pe := [(5, 1), (7, 1), (23, 1), (421, 1), (577, 1), (983, 1), (259703101321, 1), (12008645459970637, 1)], hprime := hprime_5353, heq := rfl },
  { C := 125067215, D := 65691648, P := 89228129153, Q := 84938703360, lo := 845895, hi := 1691787, k := 13192577055665, N0 := 124534891297592465699492825205076755535, pe := [(5, 1), (7, 1), (79513997, 1), (2504797597, 1), (17865154592188349389, 1)], hprime := hprime_5354, heq := rfl },
  { C := 125067215, D := 65691648, P := 174452628109, Q := 166066064640, lo := 8459565, hi := 16919127, k := 2579128907005, N0 := 476038460851557298898259164485911579395, pe := [(5, 1), (7, 1), (23, 1), (251, 1), (2355984562874253539374225653836389, 1)], hprime := hprime_5355, heq := rfl },
  { C := 125067215, D := 65691648, P := 195759480967, Q := 186348818880, lo := 846120, hi := 1692237, k := 28935773231575, N0 := 599422555905708801520708871370541622825, pe := [(5, 2), (7, 1), (23, 1), (71, 1), (563, 1), (3725636269734920770406414835421, 1)], hprime := hprime_5356, heq := rfl },
  { C := 125067215, D := 65691648, P := 131952882713, Q := 125609568000, lo := 846272, hi := 1692540, k := 19500839573705, N0 := 272348655920193960529199459310030186295, pe := [(5, 1), (7, 1), (41, 1), (149, 1), (307, 1), (536273, 1), (64341323279, 1), (120246590428997, 1)], hprime := hprime_5357, heq := rfl },
  { C := 125067215, D := 65691648, P := 10677143371, Q := 10163865600, lo := 846741, hi := 1693479, k := 1577062335835, N0 := 1783189999431875467544123156721728165, pe := [(5, 1), (7, 1), (23, 1), (330227, 1), (6707939860874829683951914939, 1)], hprime := hprime_5358, heq := rfl },
  { C := 125067215, D := 65691648, P := 195728794189, Q := 186319607040, lo := 847099, hi := 1694194, k := 28897813590205, N0 := 599234641786116450766882118389514768195, pe := [(5, 1), (7, 1), (23, 1), (34757, 1), (4865441160871, 1), (4401863010731668717, 1)], hprime := hprime_5359, heq := rfl },
  { C := 125067215, D := 65691648, P := 89217794447, Q := 84928865280, lo := 847498, hi := 1694993, k := 13166097607775, N0 := 124506044578794301296101944843284894625, pe := [(5, 3), (7, 1), (23, 1), (137, 1), (523, 1), (1523, 1), (56693384951953351618526269, 1)], hprime := hprime_5360, heq := rfl },
  { C := 125067215, D := 65691648, P := 195711745979, Q := 186303378240, lo := 847643, hi := 1695284, k := 28876724900555, N0 := 599130257782378052198298885404527553845, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (2803, 1), (32957, 1), (424034313882377465408229821, 1)], hprime := hprime_5361, heq := rfl },
  { C := 125067215, D := 65691648, P := 131932340237, Q := 125590012800, lo := 847721, hi := 1695439, k := 19464472158845, N0 := 272263863282017954386984154546813345155, pe := [(5, 1), (7, 1), (89, 1), (2441318323, 1), (35802020834843932230361939, 1)], hprime := hprime_5362, heq := rfl },
  { C := 125067215, D := 65691648, P := 10676578637, Q := 10163328000, lo := 847745, hi := 1695487, k := 1575111002045, N0 := 1783001369445389530466060376848037955, pe := [(5, 1), (7, 1), (19, 1), (1733, 1), (30391, 1), (83813783, 1), (607394751497981423, 1)], hprime := hprime_5363, heq := rfl },
  { C := 125067215, D := 65691648, P := 195708336337, Q := 186300132480, lo := 847752, hi := 1695502, k := 28872507162625, N0 := 599109382072719097881266854693627723775, pe := [(5, 2), (7, 1), (23, 2), (79, 1), (258031, 1), (289019, 1), (1098467037214317444307, 1)], hprime := hprime_5364, heq := rfl },
  { C := 125067215, D := 65691648, P := 195681059201, Q := 186274166400, lo := 848626, hi := 1697249, k := 28838765259185, N0 := 598942389488512168105225999639600436815, pe := [(5, 1), (7, 1), (23, 1), (411491, 1), (1260691, 1), (1434234539907795576262043, 1)], hprime := hprime_5365, heq := rfl },
  { C := 125067215, D := 65691648, P := 195667420633, Q := 186261183360, lo := 849064, hi := 1698124, k := 28821894307465, N0 := 598858901925118506390682499201367695735, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (47, 1), (443, 1), (36877, 1), (206351, 1), (142413563, 1), (1136882375803, 1)], hprime := hprime_5366, heq := rfl },
  { C := 125067215, D := 65691648, P := 20393190449, Q := 19412816640, lo := 8490814, hi := 16981624, k := 300385815905, N0 := 6505150661603156591695827610034254495, pe := [(5, 1), (7, 1), (37, 1), (463, 1), (10766617, 1), (1126778803, 1), (894311195142797, 1)], hprime := hprime_5367, heq := rfl },
  { C := 125067215, D := 65691648, P := 195660601349, Q := 186254691840, lo := 849283, hi := 1698562, k := 28813458831605, N0 := 598817160325599126326779980754446550795, pe := [(5, 1), (7, 1), (23, 1), (23689, 1), (31401589296790743945510258882871, 1)], hprime := hprime_5368, heq := rfl },
  { C := 125067215, D := 65691648, P := 44095695857, Q := 41975902080, lo := 849298, hi := 1698593, k := 6493521627425, N0 := 30414443210557026343238768377929610975, pe := [(5, 2), (7, 1), (31, 1), (37, 1), (157, 1), (965114301756674295907868003263, 1)], hprime := hprime_5369, heq := rfl },
  { C := 125067215, D := 65691648, P := 195646962781, Q := 186241708800, lo := 849721, hi := 1699439, k := 28796587879885, N0 := 598733681490915267785713407404994712115, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (79, 1), (9592447, 1), (51656824936017025728752669, 1)], hprime := hprime_5370, heq := rfl },
  { C := 125067215, D := 65691648, P := 67794361451, Q := 64535311680, lo := 849797, hi := 1699590, k := 9977525768315, N0 := 71891015486199049346567963312667946885, pe := [(5, 1), (7, 1), (2054029013891401409901941808933369911, 1)], hprime := hprime_5371, heq := rfl },
  { C := 125067215, D := 65691648, P := 195640143497, Q := 186235217280, lo := 849940, hi := 1699878, k := 28788152404025, N0 := 598691944255750789308549352502464018375, pe := [(5, 3), (7, 1), (23, 1), (557, 1), (53408739744260025585918293654111, 1)], hprime := hprime_5372, heq := rfl },
  { C := 125067215, D := 65691648, P := 89200569937, Q := 84912468480, lo := 850184, hi := 1700365, k := 13121965194625, N0 := 124457974139355209808789686994672091775, pe := [(5, 2), (7, 1), (11551, 1), (507038671464823, 1), (121429445274234761, 1)], hprime := hprime_5373, heq := rfl },
  { C := 125067215, D := 65691648, P := 195626504929, Q := 186222234240, lo := 850379, hi := 1700756, k := 28771281452305, N0 := 598608474149776733940959706241793082095, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (14188593648883, 1), (888291727427890962307, 1)], hprime := hprime_5374, heq := rfl },
  { C := 125067215, D := 65691648, P := 131894679031, Q := 125554161600, lo := 850392, hi := 1700781, k := 19397798564935, N0 := 272108444399683927944297069724767579065, pe := [(5, 1), (7, 1), (97132982363, 1), (80040031652622182824347593, 1)], hprime := hprime_5375, heq := rfl },
  { C := 125067215, D := 65691648, P := 195616276003, Q := 186212496960, lo := 850709, hi := 1701415, k := 28758628238515, N0 := 598545875389106731303663627147631524685, pe := [(5, 1), (7, 1), (23, 1), (63667, 1), (1183411, 1), (13109197, 1), (752792847351505253, 1)], hprime := hprime_5376, heq := rfl },
  { C := 125067215, D := 65691648, P := 51713389667, Q := 49227393600, lo := 850919, hi := 1701835, k := 7600795838195, N0 := 41830540816319724753790812268728129805, pe := [(5, 1), (7, 1), (103619, 1), (2212229, 1), (9735073, 1), (535570620045239201, 1)], hprime := hprime_5377, heq := rfl },
  { C := 125067215, D := 65691648, P := 131884407793, Q := 125544384000, lo := 851123, hi := 1702244, k := 19379614857505, N0 := 272066065132745361173070757309352822495, pe := [(5, 1), (7, 1), (51637, 1), (842801, 1), (1114031, 1), (160333033726973404831, 1)], hprime := hprime_5378, heq := rfl },
  { C := 125067215, D := 65691648, P := 6786220913, Q := 6459989760, lo := 851433, hi := 1702863, k := 996831381665, N0 := 720349824371825556075844793844381535, pe := [(5, 1), (7, 2), (23, 1), (43, 1), (196556852081, 1), (15124913183461954127, 1)], hprime := hprime_5379, heq := rfl },
  { C := 125067215, D := 65691648, P := 121948696901, Q := 116086185600, lo := 8520987, hi := 17041970, k := 1789908536885, N0 := 232616939257336644824657992648763847115, pe := [(5, 1), (7, 1), (59, 1), (607, 1), (2657568181, 1), (69830986063119741634513, 1)], hprime := hprime_5380, heq := rfl },
  { C := 125067215, D := 65691648, P := 195565131373, Q := 186163810560, lo := 852362, hi := 1704721, k := 28695362169565, N0 := 598232930684749360967990946551216313635, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (67, 1), (89, 1), (9586636795431187993550464310953, 1)], hprime := hprime_5381, heq := rfl },
  { C := 125067215, D := 65691648, P := 131863865317, Q := 125524828800, lo := 852591, hi := 1705179, k := 19343247442645, N0 := 271981316500116287417646007297603501355, pe := [(5, 1), (7, 1), (4993, 1), (2314059328920919, 1), (672566097580730959, 1)], hprime := hprime_5382, heq := rfl },
  { C := 125067215, D := 65691648, P := 67783963277, Q := 64525413120, lo := 852638, hi := 1705273, k := 9942750579965, N0 := 71868963873124358443118692924343333635, pe := [(5, 1), (7, 1), (659, 1), (2708171, 1), (3471311237, 1), (331450201525518877, 1)], hprime := hprime_5383, heq := rfl },
  { C := 125067215, D := 65691648, P := 131853594079, Q := 125515051200, lo := 853327, hi := 1706650, k := 19325063735215, N0 := 271938947134425780433447569701268936785, pe := [(5, 1), (7, 1), (47, 1), (211, 1), (783471231606406835112714299258903, 1)], hprime := hprime_5384, heq := rfl },
  { C := 125067215, D := 65691648, P := 29191279753, Q := 27787979520, lo := 853503, hi := 1707002, k := 4277524500025, N0 := 13328882422438328545329000435191378375, pe := [(5, 3), (7, 1), (213131, 1), (270953, 1), (66219481, 1), (3983449582489567, 1)], hprime := hprime_5385, heq := rfl },
  { C := 125067215, D := 65691648, P := 195527625311, Q := 186128107200, lo := 853578, hi := 1707154, k := 28648967052335, N0 := 598003489910116533297131004684498035665, pe := [(5, 1), (7, 1), (23, 1), (107577919796147, 1), (6905334101615704760399, 1)], hprime := hprime_5386, heq := rfl },
  { C := 125067215, D := 65691648, P := 195524215669, Q := 186124861440, lo := 853689, hi := 1707375, k := 28644749314405, N0 := 597982633840054636120422059923355235995, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (583397, 1), (21581244657790681733010626633, 1)], hprime := hprime_5387, heq := rfl },
  { C := 125067215, D := 65691648, P := 10673190233, Q := 10160102400, lo := 853822, hi := 1707642, k := 1563402999305, N0 := 1781869799051603363569593794714888695, pe := [(5, 1), (7, 1), (8058832671541, 1), (6317362298261196212297, 1)], hprime := hprime_5388, heq := rfl },
  { C := 125067215, D := 65691648, P := 6524127829, Q := 6210489600, lo := 8540031, hi := 17080059, k := 95544695365, N0 := 665781820565873942001643366521480635, pe := [(5, 1), (7, 1), (349, 1), (27230669, 1), (153913283, 1), (13004811093422107, 1)], hprime := hprime_5389, heq := rfl },
  { C := 125067215, D := 65691648, P := 131843322841, Q := 125505273600, lo := 854064, hi := 1708124, k := 19306880027785, N0 := 271896581069151293378258423711294436215, pe := [(5, 1), (7, 1), (907, 1), (80669, 1), (112979, 1), (5239789, 1), (179353648900456213, 1)], hprime := hprime_5390, heq := rfl },
  { C := 125067215, D := 65691648, P := 174432170257, Q := 166046590080, lo := 8542391, hi := 17084779, k := 2553822479425, N0 := 475926817925452896636650159288232278975, pe := [(5, 2), (7, 1), (23, 1), (97, 1), (21111817014017, 1), (57740022065902747031, 1)], hprime := hprime_5391, heq := rfl },
  { C := 125067215, D := 65691648, P := 195507167459, Q := 186108632640, lo := 854244, hi := 1708484, k := 28623660624755, N0 := 597878358945188777220300415548129301645, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (8203740321480593, 1), (1926225778113652759, 1)], hprime := hprime_5392, heq := rfl },
  { C := 125067215, D := 65691648, P := 195493528891, Q := 186095649600, lo := 854688, hi := 1709373, k := 28606789673035, N0 := 597794945575828442480310795364534230965, pe := [(5, 1), (7, 1), (23, 1), (742602416864383158360634528403148113, 1)], hprime := hprime_5393, heq := rfl },
  { C := 125067215, D := 65691648, P := 89169565819, Q := 84882954240, lo := 855065, hi := 1710127, k := 13042526850955, N0 := 124371470737822070064396132543445987445, pe := [(5, 1), (7, 1), (727, 1), (21323, 1), (98843449, 1), (2319114102550314406763, 1)], hprime := hprime_5394, heq := rfl },
  { C := 125067215, D := 65691648, P := 195476480681, Q := 186079420800, lo := 855244, hi := 1710484, k := 28585700983385, N0 := 597690687047293464530458389280772488615, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (20771, 1), (43591, 1), (4852210866731854896950327, 1)], hprime := hprime_5395, heq := rfl },
  { C := 125067215, D := 65691648, P := 195473071039, Q := 186076175040, lo := 855355, hi := 1710707, k := 28581483245455, N0 := 597669836432675194337172523950117752945, pe := [(5, 1), (7, 1), (23, 2), (1237627, 1), (4800242459, 1), (5433562568294641091, 1)], hprime := hprime_5396, heq := rfl },
  { C := 125067215, D := 65691648, P := 67773565103, Q := 64515514560, lo := 855499, hi := 1710996, k := 9907975391615, N0 := 71846915642588007792137643461803603585, pe := [(5, 1), (7, 1), (6782390286403, 1), (302661588566341719559577, 1)], hprime := hprime_5397, heq := rfl },
  { C := 125067215, D := 65691648, P := 89166120917, Q := 84879674880, lo := 855611, hi := 1711219, k := 13033700368325, N0 := 124361861105068961277937206626347606075, pe := [(5, 2), (7, 1), (13, 1), (15263, 1), (38872943, 1), (92133694408901172862297, 1)], hprime := hprime_5398, heq := rfl },
  { C := 125067215, D := 65691648, P := 131819356619, Q := 125482459200, lo := 855789, hi := 1711575, k := 19264451377115, N0 := 271797739751795345528964328203865294885, pe := [(5, 1), (7, 1), (1467804167, 1), (5290657896867895136176555633, 1)], hprime := hprime_5399, heq := rfl },
  { C := 125067215, D := 65691648, P := 195456022829, Q := 186059946240, lo := 855912, hi := 1711821, k := 28560394555805, N0 := 597565588815027470354166276727332138595, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (415187, 1), (105171249076224122019910241101, 1)], hprime := hprime_5400, heq := rfl },
  { C := 125067215, D := 65691648, P := 34333911967, Q := 32683392000, lo := 856131, hi := 1712259, k := 5015652170095, N0 := 18438859026636837797840001881028789905, pe := [(5, 1), (7, 1), (526824543618195365652571482315108283, 1)], hprime := hprime_5401, heq := rfl },
  { C := 125067215, D := 65691648, P := 195445793903, Q := 186050208960, lo := 856247, hi := 1712490, k := 28547741342015, N0 := 597503044608793737551100991938051221185, pe := [(5, 1), (7, 1), (23, 1), (359, 1), (621969421, 1), (3324151130043682653590903, 1)], hprime := hprime_5402, heq := rfl },
  { C := 125067215, D := 65691648, P := 195442384261, Q := 186046963200, lo := 856358, hi := 1712713, k := 28543523604085, N0 := 597482197267441643547868974265689323915, pe := [(5, 1), (7, 1), (23, 1), (12473, 1), (6214865660413, 1), (9574727470632052147, 1)], hprime := hprime_5403, heq := rfl },
  { C := 125067215, D := 65691648, P := 13085467729, Q := 12456415440, lo := 856386, hi := 1712769, k := 1911014085505, N0 := 2678341599573790344331578402743200895, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (43, 1), (269, 1), (907, 1), (12157, 1), (548854879, 1), (2795819930381, 1)], hprime := hprime_5404, heq := rfl },
  { C := 125067215, D := 65691648, P := 7955230093, Q := 7572801600, lo := 856418, hi := 1712833, k := 1161746372605, N0 := 989903719759049903821648025036859395, pe := [(5, 1), (7, 2), (13, 1), (83, 1), (2293, 1), (1320077173, 1), (1237092150333768041, 1)], hprime := hprime_5405, heq := rfl },
  { C := 125067215, D := 65691648, P := 131798814143, Q := 125462904000, lo := 857274, hi := 1714545, k := 19228083962255, N0 := 271713032924435857540990605206010117745, pe := [(5, 1), (7, 1), (7763229512126738786885445863028860507, 1)], hprime := hprime_5406, heq := rfl },
  { C := 125067215, D := 65691648, P := 67766632987, Q := 64508915520, lo := 857418, hi := 1714833, k := 9884791932715, N0 := 71832218701418407498410399889990940885, pe := [(5, 1), (7, 1), (19, 1), (47, 1), (53, 1), (12316425018221, 1), (3520782855385683779, 1)], hprime := hprime_5407, heq := rfl },
  { C := 125067215, D := 65691648, P := 195401468557, Q := 186008014080, lo := 857700, hi := 1715396, k := 28492910748925, N0 := 597232057539523375822884775235884489475, pe := [(5, 2), (7, 1), (23, 1), (1512817, 1), (491114053741, 1), (199713980770398487, 1)], hprime := hprime_5408, heq := rfl },
  { C := 125067215, D := 65691648, P := 121941849409, Q := 116079667200, lo := 8578608, hi := 17157213, k := 1777786065265, N0 := 232590816647895352267726555632444206735, pe := [(5, 1), (7, 1), (47538503, 1), (139790937552778670656995990707, 1)], hprime := hprime_5409, heq := rfl },
  { C := 125067215, D := 65691648, P := 195394649273, Q := 186001522560, lo := 857924, hi := 1715844, k := 28484475273065, N0 := 597190372676617716386582282866039210135, pe := [(5, 1), (7, 1), (23, 2), (20809, 1), (67061, 1), (16680311, 1), (1385682404552075831, 1)], hprime := hprime_5410, heq := rfl },
  { C := 125067215, D := 65691648, P := 195374191421, Q := 185982048000, lo := 858597, hi := 1717190, k := 28459168845485, N0 := 597065326816610541251151732845284274515, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (1031, 1), (286932253, 1), (47305546883580156717937, 1)], hprime := hprime_5411, heq := rfl },
  { C := 125067215, D := 65691648, P := 195370781779, Q := 185978802240, lo := 858709, hi := 1717415, k := 28454951107555, N0 := 597044487112879525024712026375605666845, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (25574833459536497109647120427312301, 1)], hprime := hprime_5412, heq := rfl },
  { C := 125067215, D := 65691648, P := 6771283373, Q := 6445770240, lo := 858932, hi := 1717862, k := 985952994845, N0 := 717182100567643001573461687032297955, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (13337, 1), (71273513, 1), (2486027308072676063, 1)], hprime := hprime_5413, heq := rfl },
  { C := 125067215, D := 65691648, P := 6785246791, Q := 6459062400, lo := 858969, hi := 1717936, k := 987943613335, N0 := 720143027853624497774282489277762665, pe := [(5, 1), (7, 1), (23, 1), (79, 1), (181, 1), (8573, 1), (43133, 1), (103474573, 1), (1635087813971, 1)], hprime := hprime_5414, heq := rfl },
  { C := 125067215, D := 65691648, P := 195360552853, Q := 185969064960, lo := 859046, hi := 1718089, k := 28442297893765, N0 := 596981970183863927138762138738765069435, pe := [(5, 1), (7, 1), (23, 1), (6965184633677, 1), (106471335441638893049371, 1)], hprime := hprime_5415, heq := rfl },
  { C := 125067215, D := 65691648, P := 65094302269, Q := 61964985600, lo := 8591637, hi := 17183270, k := 947568526765, N0 := 66278544288739643531430892514656369235, pe := [(5, 1), (7, 1), (32262211, 1), (1681211711, 1), (34913097646555704101, 1)], hprime := hprime_5416, heq := rfl },
  { C := 125067215, D := 65691648, P := 11649711833, Q := 11089680000, lo := 859344, hi := 1718684, k := 1695479424905, N0 := 2122842770587435164808399567522175095, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (5462186503, 1), (11775288795807623128373, 1)], hprime := hprime_5417, heq := rfl },
  { C := 125067215, D := 65691648, P := 15201569221, Q := 14470790400, lo := 859357, hi := 1718711, k := 2212376968885, N0 := 3614633808735458215203735526297207115, pe := [(5, 1), (23, 1), (331, 1), (2363027, 1), (90813691, 1), (442505283943610203, 1)], hprime := hprime_5418, heq := rfl },
  { C := 125067215, D := 65691648, P := 195333275717, Q := 185943098880, lo := 859946, hi := 1719890, k := 28408555990325, N0 := 596815274375790305260936804703288464075, pe := [(5, 2), (7, 1), (23, 1), (53, 1), (251, 1), (11146138976278928449071391540661, 1)], hprime := hprime_5419, heq := rfl },
  { C := 125067215, D := 65691648, P := 33650827039, Q := 32033111040, lo := 8600337, hi := 17200671, k := 489354761455, N0 := 17712444131326421838920055166562396945, pe := [(5, 1), (7, 1), (2221, 1), (88069, 1), (2587252560558097727385028123, 1)], hprime := hprime_5420, heq := rfl },
  { C := 125067215, D := 65691648, P := 195323046791, Q := 185933361600, lo := 860284, hi := 1720566, k := 28395902776535, N0 := 596752769448750686738517691813521607465, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (59, 1), (661291514839512953428358322276053, 1)], hprime := hprime_5421, heq := rfl },
  { C := 125067215, D := 65691648, P := 67756234813, Q := 64499016960, lo := 860313, hi := 1720623, k := 9850016744365, N0 := 71810176108445957268209718637092682835, pe := [(5, 1), (7, 2), (15497, 1), (18913516140305222279548436270639, 1)], hprime := hprime_5422, heq := rfl },
  { C := 125067215, D := 65691648, P := 89135116799, Q := 84850160640, lo := 860558, hi := 1721114, k := 12954262024655, N0 := 124275391117046142866070094569802845745, pe := [(5, 1), (7, 1), (17, 1), (151, 1), (18465012752990333, 1), (74910313337800337, 1)], hprime := hprime_5423, heq := rfl },
  { C := 125067215, D := 65691648, P := 131750881699, Q := 125417275200, lo := 860761, hi := 1721519, k := 19143226660915, N0 := 271515435000401806686974232087726811085, pe := [(5, 1), (7, 1), (7757583857154337333913549488220766031, 1)], hprime := hprime_5424, heq := rfl },
  { C := 125067215, D := 65691648, P := 51692424071, Q := 49207435200, lo := 860958, hi := 1721913, k := 7509123486935, N0 := 41796629318452035918477815374012001065, pe := [(5, 1), (7, 1), (23615745281371031, 1), (50567508874710388789, 1)], hprime := hprime_5425, heq := rfl },
  { C := 125067215, D := 65691648, P := 131747457953, Q := 125414016000, lo := 861011, hi := 1722020, k := 19137165425105, N0 := 271501323613317486328718900822673294895, pe := [(5, 1), (7, 1), (13, 1), (37, 1), (45523, 1), (2497377251683, 1), (141854724401853293, 1)], hprime := hprime_5426, heq := rfl },
  { C := 125067215, D := 65691648, P := 195292360013, Q := 185904149760, lo := 861301, hi := 1722598, k := 28357943135165, N0 := 596565274307228888311583439093978068035, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (43, 1), (67, 1), (7297, 1), (23886307, 1), (39886299959879275849, 1)], hprime := hprime_5427, heq := rfl },
  { C := 125067215, D := 65691648, P := 195282131087, Q := 185894412480, lo := 861640, hi := 1723277, k := 28345289921375, N0 := 596502782473253974549379716837382565025, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (8717614650686941535248516139384473, 1)], hprime := hprime_5428, heq := rfl },
  { C := 125067215, D := 65691648, P := 15200293547, Q := 14469576000, lo := 861965, hi := 1723928, k := 2205496734395, N0 := 3614027161150510555160295268469345605, pe := [(5, 1), (23, 1), (229, 1), (137232852141655992221769328591963, 1)], hprime := hprime_5429, heq := rfl },
  { C := 125067215, D := 65691648, P := 10668672361, Q := 10155801600, lo := 862069, hi := 1724135, k := 1547792328985, N0 := 1780361597260233689232731944161335015, pe := [(5, 1), (7, 1), (15912769804803581, 1), (3196644885297084209, 1)], hprime := hprime_5430, heq := rfl },
  { C := 125067215, D := 65691648, P := 131726915477, Q := 125394460800, lo := 862516, hi := 1725029, k := 19100798010245, N0 := 271416662991782277346875260313859013755, pe := [(5, 1), (7, 1), (31181, 1), (126832410151261, 1), (1960867180802833873, 1)], hprime := hprime_5431, heq := rfl },
  { C := 125067215, D := 65691648, P := 13840627193, Q := 13175272320, lo := 862824, hi := 1725644, k := 2006217389225, N0 := 2996394581460098024270767080731577175, pe := [(5, 2), (7, 2), (60923, 1), (67589, 1), (1179750239, 1), (503518623650711, 1)], hprime := hprime_5432, heq := rfl },
  { C := 125067215, D := 65691648, P := 10668107627, Q := 10155264000, lo := 863111, hi := 1726220, k := 1545840995195, N0 := 1780173116934554506134604947936924805, pe := [(5, 1), (7, 1), (193, 1), (439, 1), (1597, 1), (165593034619, 1), (2269997524437743, 1)], hprime := hprime_5433, heq := rfl },
  { C := 125067215, D := 65691648, P := 131716644239, Q := 125384683200, lo := 863271, hi := 1726538, k := 19082614302815, N0 := 271374337631638702749467377468991969185, pe := [(5, 1), (7, 1), (17, 1), (4566442819, 1), (7175132057, 1), (13920149140779281, 1)], hprime := hprime_5434, heq := rfl },
  { C := 125067215, D := 65691648, P := 67742370581, Q := 64485818880, lo := 864205, hi := 1728407, k := 9803649826565, N0 := 71780791246208997354003820628893712635, pe := [(5, 1), (7, 1), (359, 1), (8431, 1), (3633324911, 1), (186492951616104823919, 1)], hprime := hprime_5435, heq := rfl },
  { C := 125067215, D := 65691648, P := 195190070753, Q := 185806776960, lo := 864708, hi := 1729413, k := 28231410997265, N0 := 595940503264457679241969361151200765935, pe := [(5, 1), (7, 1), (23, 1), (275449, 1), (2687607367676782584125804673883, 1)], hprime := hprime_5436, heq := rfl },
  { C := 125067215, D := 65691648, P := 195179841827, Q := 185797039680, lo := 865050, hi := 1730097, k := 28218757783475, N0 := 595878044163144527380304115477533646925, pe := [(5, 2), (7, 1), (23, 1), (431, 1), (4799, 1), (13759, 1), (67809090931, 1), (76716483224057, 1)], hprime := hprime_5437, heq := rfl },
  { C := 125067215, D := 65691648, P := 195166203259, Q := 185784056640, lo := 865507, hi := 1731011, k := 28201886831755, N0 := 595794770453141043415945328714433014645, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (37, 1), (313, 1), (1245799, 1), (2457656653, 1), (94448112601387, 1)], hprime := hprime_5438, heq := rfl },
  { C := 125067215, D := 65691648, P := 174404893121, Q := 166020624000, lo := 8655413, hi := 17310823, k := 2520080575985, N0 := 475777981057636567692617648898481984015, pe := [(5, 1), (7, 1), (23, 1), (3118697, 1), (13971441536413, 1), (13564196055975143, 1)], hprime := hprime_5439, heq := rfl },
  { C := 125067215, D := 65691648, P := 44071087903, Q := 41952476160, lo := 865662, hi := 1731322, k := 6367213823215, N0 := 30380505962109111941164560626432563985, pe := [(5, 1), (7, 1), (269, 1), (3226819539257473387271859864729959, 1)], hprime := hprime_5440, heq := rfl },
  { C := 125067215, D := 65691648, P := 195155974333, Q := 185774319360, lo := 865850, hi := 1731698, k := 28189233617965, N0 := 595732318989448969331072394243449185235, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (12289, 1), (335117, 1), (4382868299337603550061819, 1)], hprime := hprime_5441, heq := rfl },
  { C := 125067215, D := 65691648, P := 51681941273, Q := 49197456000, lo := 866070, hi := 1732137, k := 7463287311305, N0 := 41779678726289008586223324478785008695, pe := [(5, 1), (7, 2), (17, 1), (127, 1), (131, 1), (7182671, 1), (7015783553, 1), (11965005913193, 1)], hprime := hprime_5442, heq := rfl },
  { C := 125067215, D := 65691648, P := 195145745407, Q := 185764582080, lo := 866194, hi := 1732384, k := 28176580404175, N0 := 595669870799023071436253307430758194225, pe := [(5, 2), (7, 1), (23, 1), (43, 1), (3441686383354170570193576816009003, 1)], hprime := hprime_5443, heq := rfl },
  { C := 125067215, D := 65691648, P := 131675559287, Q := 125345572800, lo := 866303, hi := 1732604, k := 19009879473095, N0 := 271205069195224603649928762153124430905, pe := [(5, 1), (7, 1), (9452704861, 1), (819735343128122125490588303, 1)], hprime := hprime_5444, heq := rfl },
  { C := 125067215, D := 65691648, P := 174401483479, Q := 166017378240, lo := 8669754, hi := 17339505, k := 2515862838055, N0 := 475759378085792614669640508928909616345, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (307, 1), (32628799128575688554882376367333, 1)], hprime := hprime_5445, heq := rfl },
  { C := 125067215, D := 65691648, P := 131665288049, Q := 125335795200, lo := 867065, hi := 1734127, k := 18991695765665, N0 := 271162760337161128697567337340057706335, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (193, 1), (91859326285016820728629640334241, 1)], hprime := hprime_5446, heq := rfl },
  { C := 125067215, D := 65691648, P := 195118468271, Q := 185738616000, lo := 867111, hi := 1734219, k := 28142838500735, N0 := 595503358293855316201443442259680539265, pe := [(5, 1), (7, 1), (23, 1), (1171, 1), (36263, 1), (478434379, 1), (36412066754359817819, 1)], hprime := hprime_5447, heq := rfl },
  { C := 125067215, D := 65691648, P := 15197742199, Q := 14467147200, lo := 867231, hi := 1734460, k := 2191736265415, N0 := 3612814018714832958924631027139126585, pe := [(5, 1), (19, 1), (23, 1), (53, 1), (181, 1), (72099337841753, 1), (2390608412612129, 1)], hprime := hprime_5448, heq := rfl },
  { C := 125067215, D := 65691648, P := 131655016811, Q := 125326017600, lo := 867829, hi := 1735654, k := 18973512058235, N0 := 271120454779513673674215204133351045765, pe := [(5, 1), (7, 1), (397, 1), (6740407, 1), (28880658253, 1), (100232952833545817, 1)], hprime := hprime_5449, heq := rfl },
  { C := 125067215, D := 65691648, P := 89086888171, Q := 84804249600, lo := 868376, hi := 1736750, k := 12830691267835, N0 := 124140942019845777942463000543440956165, pe := [(5, 1), (7, 1), (659, 1), (22853, 1), (3091514977, 1), (76181058598236679561, 1)], hprime := hprime_5450, heq := rfl },
  { C := 125067215, D := 65691648, P := 32037600941, Q := 30497470080, lo := 868451, hi := 1736900, k := 4613799534365, N0 := 16054893657401467550696725330408644835, pe := [(5, 1), (7, 1), (23, 1), (2137, 1), (11467, 1), (2394571, 1), (174278113, 1), (1950233672791, 1)], hprime := hprime_5451, heq := rfl },
  { C := 125067215, D := 65691648, P := 89083443269, Q := 84800970240, lo := 868940, hi := 1737878, k := 12821864785205, N0 := 124131341297362088178011125931590933195, pe := [(5, 1), (7, 1), (19, 1), (257, 1), (375123612260611, 1), (1936209192743478529, 1)], hprime := hprime_5452, heq := rfl },
  { C := 125067215, D := 65691648, P := 195063913999, Q := 185686683840, lo := 868952, hi := 1737901, k := 28075354693855, N0 := 595170403113198231119639128627772448545, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (67, 1), (2003, 1), (2441, 1), (8353, 1), (14220859057216283988287, 1)], hprime := hprime_5453, heq := rfl },
  { C := 125067215, D := 65691648, P := 67725040291, Q := 64469321280, lo := 869122, hi := 1738241, k := 9745691179315, N0 := 71744068624758648092417000433107207885, pe := [(5, 1), (7, 1), (13, 1), (263, 1), (29014457735339, 1), (20663524457826083671, 1)], hprime := hprime_5454, heq := rfl },
  { C := 125067215, D := 65691648, P := 12657125293, Q := 12048664320, lo := 869558, hi := 1739114, k := 1820457629725, N0 := 2505864686857341029934848024538056675, pe := [(5, 2), (7, 2), (17, 1), (15959, 1), (7539923355090038361160160861, 1)], hprime := hprime_5455, heq := rfl },
  { C := 125067215, D := 65691648, P := 195043456147, Q := 185667209280, lo := 869645, hi := 1739287, k := 28050048266275, N0 := 595045568924403782941024060509954396125, pe := [(5, 3), (7, 1), (23, 1), (29567481685684660021914239031550529, 1)], hprime := hprime_5456, heq := rfl },
  { C := 125067215, D := 65691648, P := 22473826633, Q := 21393429120, lo := 8698052, hi := 17396101, k := 323145842425, N0 := 7900254113750321913319681726846451975, pe := [(5, 2), (7, 1), (45144309221430410933255324153408297, 1)], hprime := hprime_5457, heq := rfl },
  { C := 125067215, D := 65691648, P := 13078705463, Q := 12449978016, lo := 870616, hi := 1741230, k := 1878806925191, N0 := 2675574054235419085865993285179895929, pe := [(7, 1), (17, 1), (23, 1), (131, 1), (84649, 1), (48015759559, 1), (1835968592216477, 1)], hprime := hprime_5458, heq := rfl },
  { C := 125067215, D := 65691648, P := 89073108563, Q := 84791132160, lo := 870638, hi := 1741272, k := 12795385337315, N0 := 124102541357478373640157264922352953885, pe := [(5, 1), (7, 1), (16462839353, 1), (215381248635084918487688887, 1)], hprime := hprime_5459, heq := rfl },
  { C := 125067215, D := 65691648, P := 131613931859, Q := 125286907200, lo := 870896, hi := 1741790, k := 18900777228515, N0 := 270951265553084052870899587370125043485, pe := [(5, 1), (7, 1), (13, 1), (716618589191, 1), (830982193194457396854637, 1)], hprime := hprime_5460, heq := rfl },
  { C := 125067215, D := 65691648, P := 174391254553, Q := 166007640960, lo := 8713067, hi := 17426130, k := 2503209624265, N0 := 475703571352438206394078320792387738935, pe := [(5, 1), (7, 1), (23, 1), (233, 1), (691, 1), (75533, 1), (77854307, 1), (407660293, 1), (1531047883, 1)], hprime := hprime_5461, heq := rfl },
  { C := 125067215, D := 65691648, P := 194992311517, Q := 185618522880, lo := 871382, hi := 1742762, k := 27986782197325, N0 := 594733540734575745820428724235533937075, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (251, 1), (347, 1), (6207468037, 1), (16076441977437326231, 1)], hprime := hprime_5462, heq := rfl },
  { C := 125067215, D := 65691648, P := 194982082591, Q := 185608785600, lo := 871731, hi := 1743458, k := 27974128983535, N0 := 594671144916408666966471199955528360465, pe := [(5, 1), (7, 1), (23, 1), (90288763, 1), (8181770295721276188423643751, 1)], hprime := hprime_5463, heq := rfl },
  { C := 125067215, D := 65691648, P := 131596813129, Q := 125270611200, lo := 872181, hi := 1744360, k := 18870471049465, N0 := 270880785627369582756506401859925622535, pe := [(5, 1), (7, 1), (113, 2), (95153, 1), (33639668779, 1), (189356000771518967, 1)], hprime := hprime_5464, heq := rfl },
  { C := 125067215, D := 65691648, P := 8579496697, Q := 8167057920, lo := 872259, hi := 1744515, k := 1230157015465, N0 := 1151359844823003611315704100742338135, pe := [(5, 1), (7, 1), (1741, 1), (65717, 1), (1504429, 1), (191115027522702851297, 1)], hprime := hprime_5465, heq := rfl },
  { C := 125067215, D := 65691648, P := 131593389383, Q := 125267352000, lo := 872439, hi := 1744875, k := 18864409813655, N0 := 270866690742365362043297528626672426345, pe := [(5, 1), (7, 1), (89141411, 1), (343021452581, 1), (253096868435612237, 1)], hprime := hprime_5466, heq := rfl },
  { C := 125067215, D := 65691648, P := 51667964209, Q := 49184150400, lo := 872984, hi := 1745965, k := 7402172410465, N0 := 41757083284500634305856455561433093535, pe := [(5, 1), (7, 1), (337, 1), (967, 1), (151201, 1), (24213137762098877967712819, 1)], hprime := hprime_5467, heq := rfl },
  { C := 125067215, D := 65691648, P := 194934347603, Q := 185563344960, lo := 873361, hi := 1746719, k := 27915080652515, N0 := 594380007711481739716492516797374310685, pe := [(5, 1), (7, 1), (17, 1), (19, 1), (23, 1), (74827, 1), (57291629, 1), (10590044033, 1), (50352208061, 1)], hprime := hprime_5468, heq := rfl },
  { C := 125067215, D := 65691648, P := 6564359489, Q := 6248793600, lo := 873722, hi := 1747442, k := 939643652465, N0 := 674019045603894938709359680433403535, pe := [(5, 1), (7, 1), (41, 1), (469699683347661978194675735493661, 1)], hprime := hprime_5469, heq := rfl },
  { C := 125067215, D := 65691648, P := 194910480109, Q := 185540624640, lo := 874178, hi := 1748354, k := 27885556487005, N0 := 594234465840692048310276264427688799395, pe := [(5, 1), (7, 1), (23, 1), (1193, 1), (618758977930986706419201308281423, 1)], hprime := hprime_5470, heq := rfl },
  { C := 125067215, D := 65691648, P := 14259671137, Q := 13574171520, lo := 874720, hi := 1749438, k := 2038846456465, N0 := 3180581101512529211411884464358817135, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (601, 1), (4591403292389, 1), (133328061002914367, 1)], hprime := hprime_5471, heq := rfl },
  { C := 125067215, D := 65691648, P := 194893431899, Q := 185524395840, lo := 874764, hi := 1749524, k := 27864467797355, N0 := 594130518272443808415539385881746705045, pe := [(5, 1), (7, 1), (23, 1), (167, 1), (4419463073399366299070475589554407, 1)], hprime := hprime_5472, heq := rfl },
  { C := 125067215, D := 65691648, P := 13076773387, Q := 12448138752, lo := 874772, hi := 1749541, k := 1869604879387, N0 := 2674783589759011651320168238668415973, pe := [(7, 1), (17, 1), (23, 1), (47, 1), (17052088201, 1), (1219378194165422927107, 1)], hprime := hprime_5473, heq := rfl },
  { C := 125067215, D := 65691648, P := 194879793331, Q := 185511412800, lo := 875232, hi := 1750461, k := 27847596845635, N0 := 594047366764377568879857578361578706365, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (733, 1), (6977, 1), (3694109, 1), (1096707617, 1), (531590399323, 1)], hprime := hprime_5474, heq := rfl },
  { C := 125067215, D := 65691648, P := 131552304431, Q := 125228241600, lo := 875542, hi := 1751082, k := 18791674983935, N0 := 270697580725920219536204910416087960065, pe := [(5, 1), (7, 1), (31, 1), (16127, 1), (287248176376519, 1), (53857199887838653, 1)], hprime := hprime_5475, heq := rfl },
  { C := 125067215, D := 65691648, P := 28348562227, Q := 26985772800, lo := 875733, hi := 1751464, k := 4048586060995, N0 := 12570412484804044746123300344134323005, pe := [(5, 1), (7, 1), (17, 1), (21126743671939571001887899738040879, 1)], hprime := hprime_5476, heq := rfl },
  { C := 125067215, D := 65691648, P := 194859335479, Q := 185491938240, lo := 875936, hi := 1751870, k := 27822290418055, N0 := 593922650413165463543181025942302836345, pe := [(5, 1), (7, 1), (23, 1), (823, 1), (896466722131824130084875098589923, 1)], hprime := hprime_5477, heq := rfl },
  { C := 125067215, D := 65691648, P := 51660975677, Q := 49177497600, lo := 876484, hi := 1752966, k := 7371614960045, N0 := 41745787855504588092518357792593167955, pe := [(5, 1), (7, 1), (4951, 1), (240908260123522451986717591208663, 1)], hprime := hprime_5478, heq := rfl },
  { C := 125067215, D := 65691648, P := 131535185701, Q := 125211945600, lo := 876843, hi := 1753682, k := 18761368804885, N0 := 270627133804365948711904640969489179115, pe := [(5, 1), (7, 1), (19, 1), (514210913, 1), (791422518771815643027843587, 1)], hprime := hprime_5479, heq := rfl },
  { C := 125067215, D := 65691648, P := 89035214641, Q := 84755059200, lo := 876921, hi := 1753840, k := 12698294028385, N0 := 123996970165019139696965730826152179615, pe := [(5, 1), (7, 1), (177783032893, 1), (225813988139, 1), (88247391571307, 1)], hprime := hprime_5480, heq := rfl },
  { C := 125067215, D := 65691648, P := 194828648701, Q := 185462726400, lo := 876995, hi := 1753987, k := 27784330776685, N0 := 593735600435843626963570054750585319315, pe := [(5, 1), (7, 1), (23, 1), (12637, 1), (51061, 1), (131231, 1), (81792917, 1), (106490722404197, 1)], hprime := hprime_5481, heq := rfl },
  { C := 125067215, D := 65691648, P := 194821829417, Q := 185456234880, lo := 877231, hi := 1754458, k := 27775895300825, N0 := 593694037774875211955944541623672673575, pe := [(5, 2), (7, 1), (23, 1), (59, 1), (146477, 1), (17067713909836305948391527041, 1)], hprime := hprime_5482, heq := rfl },
  { C := 125067215, D := 65691648, P := 131524914463, Q := 125202168000, lo := 877625, hi := 1755246, k := 18743185097455, N0 := 270584870051988079456003534776676662545, pe := [(5, 1), (7, 1), (13, 2), (36131, 1), (102629634983, 1), (12336614504559808951, 1)], hprime := hprime_5483, heq := rfl },
  { C := 125067215, D := 65691648, P := 194808190849, Q := 185443251840, lo := 877702, hi := 1755402, k := 27759024349105, N0 := 593610916817293283527431978914237833295, pe := [(5, 1), (7, 1), (23, 1), (405211, 1), (2480767, 1), (733565328318168028144487, 1)], hprime := hprime_5484, heq := rfl },
  { C := 125067215, D := 65691648, P := 131521490717, Q := 125198908800, lo := 877886, hi := 1755769, k := 18737123861645, N0 := 270570782867954571910483008624930282355, pe := [(5, 1), (7, 1), (108827269597, 1), (71035447501849112142589349, 1)], hprime := hprime_5485, heq := rfl },
  { C := 125067215, D := 65691648, P := 15192639503, Q := 14462289600, lo := 877965, hi := 1755926, k := 2164215327455, N0 := 3610388344780348661858167641780704545, pe := [(5, 1), (23, 1), (31394681258959553581375370798093083, 1)], hprime := hprime_5486, heq := rfl },
  { C := 125067215, D := 65691648, P := 51657481411, Q := 49174171200, lo := 878245, hi := 1756488, k := 7356336234835, N0 := 41740140713981100217560643080632213165, pe := [(5, 1), (7, 2), (3399173, 1), (91963933927, 1), (545000643757050227, 1)], hprime := hprime_5487, heq := rfl },
  { C := 125067215, D := 65691648, P := 194791142639, Q := 185427023040, lo := 878293, hi := 1756582, k := 27737935659455, N0 := 593507023803481313466925894673176378945, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (71, 1), (195927665683512498606710284569823, 1)], hprime := hprime_5488, heq := rfl },
  { C := 125067215, D := 65691648, P := 24896393141, Q := 23699558400, lo := 878927, hi := 1757851, k := 3542646514085, N0 := 9695279172175953183422974197727501915, pe := [(5, 1), (7, 1), (2438339, 1), (360079637, 1), (315500191693257490583, 1)], hprime := hprime_5489, heq := rfl },
  { C := 125067215, D := 65691648, P := 12722237441, Q := 12110633808, lo := 8789370, hi := 17578738, k := 181029474353, N0 := 2531710256725817339740715342556655567, pe := [(7, 1), (13, 1), (17, 1), (23, 1), (191, 1), (3041, 1), (122502813719971479166008997, 1)], hprime := hprime_5490, heq := rfl },
  { C := 125067215, D := 65691648, P := 131504371987, Q := 125182612800, lo := 879194, hi := 1758384, k := 18706817682595, N0 := 270500352448480400731229197210131821405, pe := [(5, 1), (7, 1), (29, 1), (572136317, 1), (465802995501978176865731431, 1)], hprime := hprime_5491, heq := rfl },
  { C := 125067215, D := 65691648, P := 89021435033, Q := 84741941760, lo := 879230, hi := 1758457, k := 12662988097865, N0 := 123958591778325282949677623468185073335, pe := [(5, 1), (7, 1), (3541674050809293798562217813376716381, 1)], hprime := hprime_5492, heq := rfl },
  { C := 125067215, D := 65691648, P := 194739998009, Q := 185378336640, lo := 880069, hi := 1760136, k := 27674669590505, N0 := 593195399316481673119638436254872655895, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (617, 1), (727, 1), (346097688973, 1), (249821618992897283, 1)], hprime := hprime_5493, heq := rfl },
  { C := 125067215, D := 65691648, P := 89014545229, Q := 84735383040, lo := 880389, hi := 1760776, k := 12645335132605, N0 := 123939404812545709331535332615513609795, pe := [(5, 1), (7, 1), (151, 1), (187073, 1), (189813199, 1), (660430155546678318281, 1)], hprime := hprime_5494, heq := rfl },
  { C := 125067215, D := 65691648, P := 34312565563, Q := 32663070720, lo := 880427, hi := 1760852, k := 4874205376075, N0 := 18415937597368503645631264747154854325, pe := [(5, 2), (7, 1), (107, 1), (1847, 1), (532482222385479969195708401591, 1)], hprime := hprime_5495, heq := rfl },
  { C := 125067215, D := 65691648, P := 194726359441, Q := 185365353600, lo := 880545, hi := 1761086, k := 27657798638785, N0 := 593112313273738957385033581900561425215, pe := [(5, 1), (7, 1), (23, 1), (736785482327626034018675257019330963, 1)], hprime := hprime_5496, heq := rfl },
  { C := 125067215, D := 65691648, P := 194719540157, Q := 185358862080, lo := 880782, hi := 1761562, k := 27649363162925, N0 := 593070772434545050311100386495601035475, pe := [(5, 2), (7, 1), (23, 1), (59, 2), (36538988643457, 1), (1158457462072609187, 1)], hprime := hprime_5497, heq := rfl },
  { C := 125067215, D := 65691648, P := 13073875273, Q := 12445379856, lo := 881083, hi := 1762164, k := 1855801810681, N0 := 2673598112013673175109811015275749639, pe := [(7, 1), (13, 1), (17, 1), (23, 1), (191, 1), (16873567, 1), (23315122875103729499827, 1)], hprime := hprime_5498, heq := rfl },
  { C := 125067215, D := 65691648, P := 13738958509, Q := 13078477440, lo := 8811416, hi := 17622829, k := 195007659805, N0 := 2952532123342155535692812826366394595, pe := [(5, 1), (7, 1), (84358060666918729591223223610468417, 1)], hprime := hprime_5499, heq := rfl },
  { C := 125067215, D := 65691648, P := 10658507149, Q := 10146124800, lo := 881245, hi := 1762488, k := 1512668320765, N0 := 1776970477938237284061791005344607235, pe := [(5, 1), (7, 1), (295897478801893, 1), (171581675144792861197, 1)], hprime := hprime_5500, heq := rfl },
  { C := 125067215, D := 65691648, P := 131473558273, Q := 125153280000, lo := 881558, hi := 1763114, k := 18652266560305, N0 := 270373600796339032111637377908015039695, pe := [(5, 1), (7, 1), (111820057, 1), (79451417018599, 1), (869510606548939, 1)], hprime := hprime_5501, heq := rfl },
  { C := 125067215, D := 65691648, P := 194695672663, Q := 185336141760, lo := 881616, hi := 1763229, k := 27619838997415, N0 := 592925390953797992217522669382264605785, pe := [(5, 1), (7, 1), (23, 1), (359, 1), (11083, 1), (1017023408981, 1), (182020975347348341, 1)], hprime := hprime_5502, heq := rfl },
  { C := 125067215, D := 65691648, P := 194688853379, Q := 185329650240, lo := 881854, hi := 1763706, k := 27611403521555, N0 := 592883856661136437523697169293889892845, pe := [(5, 1), (7, 1), (23, 2), (21835559, 1), (1466498403089114351165795497, 1)], hprime := hprime_5503, heq := rfl },
  { C := 125067215, D := 65691648, P := 7949035771, Q := 7566904800, lo := 881878, hi := 1763753, k := 1127327873035, N0 := 988362714006688869761142208288638965, pe := [(5, 1), (7, 1), (13, 1), (6961, 1), (19687, 1), (15850894724457920657447989, 1)], hprime := hprime_5504, heq := rfl },
  { C := 125067215, D := 65691648, P := 194685443737, Q := 185326404480, lo := 881974, hi := 1763944, k := 27607185783625, N0 := 592863090060350022875126727192751342775, pe := [(5, 2), (7, 1), (23, 1), (2265728226272569, 1), (65010081944852645479, 1)], hprime := hprime_5505, heq := rfl },
  { C := 125067215, D := 65691648, P := 89004210523, Q := 84725544960, lo := 882134, hi := 1764266, k := 12618855684715, N0 := 123910627148335542348699099869396526485, pe := [(5, 1), (7, 3), (28658093, 1), (420652657837, 1), (5993403342395519, 1)], hprime := hprime_5506, heq := rfl },
  { C := 125067215, D := 65691648, P := 194678624453, Q := 185319912960, lo := 882212, hi := 1764421, k := 27598750307765, N0 := 592821557949865918974670458876571855435, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (1358303003, 1), (1438103346667566759553957, 1)], hprime := hprime_5507, heq := rfl },
  { C := 125067215, D := 65691648, P := 14830348087, Q := 14117400000, lo := 8822727, hi := 17645450, k := 210228732295, N0 := 3440247568287975109919518886603267705, pe := [(5, 1), (23, 1), (9221, 1), (951322831, 1), (24353765743, 1), (140029581319, 1)], hprime := hprime_5508, heq := rfl },
  { C := 125067215, D := 65691648, P := 7765959143, Q := 7392621600, lo := 8824085, hi := 17648168, k := 110069996855, N0 := 943359462625351110209247091586835145, pe := [(5, 1), (7, 1), (13, 1), (73, 1), (594595117, 1), (47766301439059794113459, 1)], hprime := hprime_5509, heq := rfl },
  { C := 125067215, D := 65691648, P := 50137475701, Q := 47727187200, lo := 8830639, hi := 17661276, k := 710090768485, N0 := 39319857601381223401501126236102639515, pe := [(5, 1), (7, 1), (17, 1), (988951, 1), (66822111801328548717130407887, 1)], hprime := hprime_5510, heq := rfl },
  { C := 125067215, D := 65691648, P := 194634299107, Q := 185277718080, lo := 883767, hi := 1767531, k := 27543919714675, N0 := 592551634692102819013954731119577603725, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (491, 1), (23064044718632579708093206863323, 1)], hprime := hprime_5511, heq := rfl },
  { C := 125067215, D := 65691648, P := 18330268889, Q := 17449084800, lo := 884098, hi := 1768194, k := 2593059126665, N0 := 5255634088354869893371398013652681335, pe := [(5, 1), (7, 1), (2309, 1), (65032903401037801068754538311609, 1)], hprime := hprime_5512, heq := rfl },
  { C := 125067215, D := 65691648, P := 194624070181, Q := 185267980800, lo := 884127, hi := 1768251, k := 27531266500885, N0 := 592489353438251906811881874879821371115, pe := [(5, 1), (7, 1), (23, 1), (229, 1), (916261938048187, 1), (3507757339283869241, 1)], hprime := hprime_5513, heq := rfl },
  { C := 125067215, D := 65691648, P := 131439320813, Q := 125120688000, lo := 884202, hi := 1768401, k := 18591654202205, N0 := 270232800465017721784966767861685957795, pe := [(5, 1), (7, 1), (9212491, 1), (3609518607883, 1), (232190077203720329, 1)], hprime := hprime_5514, heq := rfl },
  { C := 125067215, D := 65691648, P := 194617250897, Q := 185261489280, lo := 884367, hi := 1768731, k := 27522831025025, N0 := 592447834420832507671640997196813237375, pe := [(5, 3), (7, 1), (23, 1), (122321, 1), (549001, 1), (438369236412327191706179, 1)], hprime := hprime_5515, heq := rfl },
  { C := 125067215, D := 65691648, P := 131432473321, Q := 125114169600, lo := 884733, hi := 1769463, k := 18579531730585, N0 := 270204644799308152958311701327566893415, pe := [(5, 1), (7, 1), (491, 1), (19189987, 1), (819348368438277452150124557, 1)], hprime := hprime_5516, heq := rfl },
  { C := 125067215, D := 65691648, P := 44042964527, Q := 41925703680, lo := 885178, hi := 1770353, k := 6222862046975, N0 := 30341743732799561999998543751614343425, pe := [(5, 2), (7, 1), (57899, 1), (1633939332551, 1), (1832717374466217259, 1)], hprime := hprime_5517, heq := rfl },
  { C := 125067215, D := 65691648, P := 194593383403, Q := 185238768960, lo := 885208, hi := 1770413, k := 27493306859515, N0 := 592302529316296227345986392110309703685, pe := [(5, 1), (7, 1), (23, 1), (735779539523349350740355766596658017, 1)], hprime := hprime_5518, heq := rfl },
  { C := 125067215, D := 65691648, P := 67669583363, Q := 64416528960, lo := 885258, hi := 1770512, k := 9560223508115, N0 := 71626619376833215168079299754574879085, pe := [(5, 1), (7, 1), (1698807796553059, 1), (1204653547911930688709, 1)], hprime := hprime_5519, heq := rfl },
  { C := 125067215, D := 65691648, P := 131422202083, Q := 125104392000, lo := 885530, hi := 1771058, k := 18561348023155, N0 := 270162414051090482992503511198355016845, pe := [(5, 1), (7, 1), (30023509, 1), (1448121167, 1), (8660771321, 1), (20499060709, 1)], hprime := hprime_5520, heq := rfl },
  { C := 125067215, D := 65691648, P := 15188812481, Q := 14458646400, lo := 886195, hi := 1772388, k := 2143574623985, N0 := 3608569623899247472537577062901152015, pe := [(5, 1), (23, 1), (541, 1), (1291, 1), (4045267, 1), (11106227098718400522793, 1)], hprime := hprime_5521, heq := rfl },
  { C := 125067215, D := 65691648, P := 88980096209, Q := 84702589440, lo := 886235, hi := 1772466, k := 12557070306305, N0 := 123843492259321388795841506615277188095, pe := [(5, 1), (7, 2), (23, 1), (29, 1), (30363944407, 1), (24958764559181883363599, 1)], hprime := hprime_5522, heq := rfl },
  { C := 125067215, D := 65691648, P := 194542238773, Q := 185190082560, lo := 887016, hi := 1774030, k := 27430040790565, N0 := 591991221245026952037237540660313692635, pe := [(5, 1), (7, 1), (23, 1), (7949, 1), (2192223223, 1), (109676598049, 1), (384776149309, 1)], hprime := hprime_5523, heq := rfl },
  { C := 125067215, D := 65691648, P := 67662651247, Q := 64409929920, lo := 887319, hi := 1774634, k := 9537040049215, N0 := 71611944985919216557473529021328104385, pe := [(5, 1), (7, 1), (409, 1), (2052899657, 1), (2436836521062813236058347, 1)], hprime := hprime_5524, heq := rfl },
  { C := 125067215, D := 65691648, P := 131398235861, Q := 125081577600, lo := 887397, hi := 1774792, k := 18518919372485, N0 := 270063888473533775018431646032705331515, pe := [(5, 1), (7, 1), (709, 1), (10883090407960256901810664760536181, 1)], hprime := hprime_5525, heq := rfl },
  { C := 125067215, D := 65691648, P := 13070977159, Q := 12442620960, lo := 887489, hi := 1774975, k := 1841998741975, N0 := 2672412897031461909629510207532547625, pe := [(5, 3), (7, 1), (17, 1), (23, 1), (29389, 1), (265787125151037030326517217, 1)], hprime := hprime_5526, heq := rfl },
  { C := 125067215, D := 65691648, P := 1075881371, Q := 1024160928, lo := 887504, hi := 1775004, k := 151613706923, N0 := 18105737638908415128492671413677397, pe := [(7, 1), (23, 1), (43, 1), (109, 1), (151, 1), (224338728407, 1), (708295026377803, 1)], hprime := hprime_5527, heq := rfl },
  { C := 125067215, D := 65691648, P := 131391388369, Q := 125075059200, lo := 887932, hi := 1775862, k := 18506796900865, N0 := 270035741608933592669134690448879771135, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (419, 1), (575583781181, 1), (60021027584012605703, 1)], hprime := hprime_5528, heq := rfl },
  { C := 125067215, D := 65691648, P := 67659185189, Q := 64406630400, lo := 888353, hi := 1776703, k := 9525448319765, N0 := 71604608354218607294248680475668864235, pe := [(5, 1), (7, 2), (29, 1), (31057501615124879, 1), (324496767529924133, 1)], hprime := hprime_5529, heq := rfl },
  { C := 125067215, D := 65691648, P := 194501323069, Q := 185151133440, lo := 888469, hi := 1776936, k := 27379427935405, N0 := 591742233706802703211207717349587974995, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (4057, 1), (55870683587, 1), (249461966370982232377, 1)], hprime := hprime_5530, heq := rfl },
  { C := 125067215, D := 65691648, P := 194491094143, Q := 185141396160, lo := 888833, hi := 1777664, k := 27366774721615, N0 := 591679995005412081479834880667638641585, pe := [(5, 1), (7, 1), (23, 1), (593, 1), (1669, 1), (742642800897294056748068187241, 1)], hprime := hprime_5531, heq := rfl },
  { C := 125067215, D := 65691648, P := 194480865217, Q := 185131658880, lo := 889198, hi := 1778392, k := 27354121507825, N0 := 591617759577287635938515891643982146575, pe := [(5, 2), (7, 1), (19, 1), (23, 1), (29, 1), (1201, 1), (222116443763539265196215934833, 1)], hprime := hprime_5532, heq := rfl },
  { C := 125067215, D := 65691648, P := 194474045933, Q := 185125167360, lo := 889441, hi := 1778879, k := 27345686031965, N0 := 591576271110352547905444258771707171235, pe := [(5, 1), (7, 1), (23, 1), (322951, 1), (326881, 1), (360853, 1), (1725560159, 1), (11179647971, 1)], hprime := hprime_5533, heq := rfl },
  { C := 125067215, D := 65691648, P := 13070011121, Q := 12441701328, lo := 889646, hi := 1779288, k := 1837397719073, N0 := 2672017883762530867964978030651361247, pe := [(7, 1), (17, 1), (23, 1), (2591, 1), (114012324367, 1), (3304801281887401823, 1)], hprime := hprime_5534, heq := rfl },
  { C := 125067215, D := 65691648, P := 88959426797, Q := 84682913280, lo := 889781, hi := 1779560, k := 12504111410525, N0 := 123785962547925634518439313625632051875, pe := [(5, 4), (7, 1), (17, 1), (410087, 1), (17434057, 1), (232793020656425802523, 1)], hprime := hprime_5535, heq := rfl },
  { C := 125067215, D := 65691648, P := 194463817007, Q := 185115430080, lo := 889806, hi := 1779608, k := 27333032818175, N0 := 591514041137671729347548349178538740225, pe := [(5, 2), (7, 1), (23, 1), (195751, 1), (1134583, 1), (661696613731539655570793, 1)], hprime := hprime_5536, heq := rfl },
  { C := 125067215, D := 65691648, P := 172563686441, Q := 164267913600, lo := 88997417, hi := 177994832, k := 242502093785, N0 := 465785304975970928455678699924600370215, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (10917269541215772376788437827835471, 1)], hprime := hprime_5537, heq := rfl },
  { C := 125067215, D := 65691648, P := 131357150909, Q := 125042467200, lo := 890618, hi := 1781233, k := 18446184542765, N0 := 269895029288706147116045189905485729235, pe := [(5, 1), (7, 1), (13388381, 1), (575968561927382401023790041541, 1)], hprime := hprime_5538, heq := rfl },
  { C := 125067215, D := 65691648, P := 120561803, Q := 114766080, lo := 891008, hi := 1782012, k := 16922811035, N0 := 227356258687677775431529881822565, pe := [(5, 1), (13, 1), (19, 1), (103, 1), (107, 1), (63905173823, 1), (261386367602813, 1)], hprime := hprime_5539, heq := rfl },
  { C := 125067215, D := 65691648, P := 194422901303, Q := 185076480960, lo := 891269, hi := 1782535, k := 27282419963015, N0 := 591265153979610217016503187388793400185, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (1889, 1), (5803361760615919089484005656759, 1)], hprime := hprime_5540, heq := rfl },
  { C := 125067215, D := 65691648, P := 194419491661, Q := 185073235200, lo := 891391, hi := 1782779, k := 27278202225085, N0 := 591244415747130662681732758326192782915, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (1289, 1), (2362666688579, 1), (4087556647030668607, 1)], hprime := hprime_5541, heq := rfl },
  { C := 125067215, D := 65691648, P := 194402443451, Q := 185057006400, lo := 892002, hi := 1784002, k := 27257113535435, N0 := 591140730040176517991303692443677760565, pe := [(5, 1), (7, 1), (23, 1), (101, 1), (659, 1), (1367, 1), (8070857887671269376360419561, 1)], hprime := hprime_5542, heq := rfl },
  { C := 125067215, D := 65691648, P := 32019741751, Q := 30480468480, lo := 892553, hi := 1785103, k := 4486709716615, N0 := 16036998717816032907012457085890910585, pe := [(5, 1), (7, 1), (23, 1), (19921737537659668207468890789926597, 1)], hprime := hprime_5543, heq := rfl },
  { C := 125067215, D := 65691648, P := 88942202287, Q := 84666516480, lo := 892760, hi := 1785517, k := 12459978997375, N0 := 123738031331446215249987232421524849025, pe := [(5, 2), (7, 1), (13, 2), (47, 1), (313, 1), (284404362211395662948317884097, 1)], hprime := hprime_5544, heq := rfl },
  { C := 125067215, D := 65691648, P := 131329760941, Q := 125016393600, lo := 892779, hi := 1785555, k := 18397694656285, N0 := 269782485835852350105647922321651007715, pe := [(5, 1), (7, 1), (709, 1), (3701, 1), (2937516991702961276925584611961, 1)], hprime := hprime_5545, heq := rfl },
  { C := 125067215, D := 65691648, P := 194371756673, Q := 185027794560, lo := 893105, hi := 1786208, k := 27219153894065, N0 := 590954118680522290878908307463200589135, pe := [(5, 1), (7, 1), (23, 1), (331, 1), (14821, 1), (1153858327, 1), (129688030182173904691, 1)], hprime := hprime_5546, heq := rfl },
  { C := 125067215, D := 65691648, P := 194351298821, Q := 185008320000, lo := 893842, hi := 1787682, k := 27193847466485, N0 := 590829727473750353754247289101013333515, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (89, 1), (10273, 1), (42249888051296079754107589661, 1)], hprime := hprime_5547, heq := rfl },
  { C := 125067215, D := 65691648, P := 121900764457, Q := 116040556800, lo := 8941545, hi := 17883086, k := 1705051235545, N0 := 232434111795130449596891321860553628455, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (6714837838946423504171351202096017, 1)], hprime := hprime_5548, heq := rfl },
  { C := 125067215, D := 65691648, P := 88931867581, Q := 84656678400, lo := 894557, hi := 1789112, k := 12433499549485, N0 := 123709277056693273199919509351684706515, pe := [(5, 1), (7, 2), (859, 1), (971, 1), (1429, 1), (20357, 1), (20810273376325936844791, 1)], hprime := hprime_5549, heq := rfl },
  { C := 125067215, D := 65691648, P := 194330840969, Q := 184988845440, lo := 894581, hi := 1789159, k := 27168541038905, N0 := 590705349360043121389801661371997431495, pe := [(5, 1), (7, 1), (23, 1), (131, 1), (331, 1), (165373007, 1), (1939430923, 1), (52763888607679, 1)], hprime := hprime_5550, heq := rfl },
  { C := 125067215, D := 65691648, P := 194320612043, Q := 184979108160, lo := 894951, hi := 1789898, k := 27155887825115, N0 := 590643165213088769492659618994928738085, pe := [(5, 1), (7, 1), (23, 1), (38303, 1), (732029, 1), (2796772246409, 1), (9356450499059, 1)], hprime := hprime_5551, heq := rfl },
  { C := 125067215, D := 65691648, P := 131295523481, Q := 124983801600, lo := 895496, hi := 1790990, k := 18337082298185, N0 := 269641839523945303132744253905458245815, pe := [(5, 1), (7, 1), (1187, 1), (5670839, 1), (1144514239966929400622257913, 1)], hprime := hprime_5552, heq := rfl },
  { C := 125067215, D := 65691648, P := 24889122529, Q := 23692636800, lo := 895719, hi := 1791434, k := 3475219106065, N0 := 9689617075462667700737019346967901935, pe := [(5, 1), (7, 1), (647, 1), (3331, 1), (76897721, 1), (2955335917, 1), (565248392509, 1)], hprime := hprime_5553, heq := rfl },
  { C := 125067215, D := 65691648, P := 194296744549, Q := 184956387840, lo := 895815, hi := 1791626, k := 27126363659605, N0 := 590498081599563744693982038786240602795, pe := [(5, 1), (7, 1), (17, 1), (23, 2), (66449, 1), (561313, 1), (50298183748015593461257, 1)], hprime := hprime_5554, heq := rfl },
  { C := 125067215, D := 65691648, P := 194286515623, Q := 184946650560, lo := 896185, hi := 1792368, k := 27113710445815, N0 := 590435908363496646763686155270148037385, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (1283, 1), (3719, 1), (4877, 1), (123517, 1), (13430462093404618771, 1)], hprime := hprime_5555, heq := rfl },
  { C := 125067215, D := 65691648, P := 84539617531, Q := 80475494400, lo := 8962304, hi := 17924605, k := 1179734196235, N0 := 111791186088876764616756982522490699765, pe := [(5, 1), (7, 1), (373, 1), (521, 1), (102841447, 1), (4276288573, 1), (37372984543673, 1)], hprime := hprime_5556, heq := rfl },
  { C := 125067215, D := 65691648, P := 194276286697, Q := 184936913280, lo := 896557, hi := 1793110, k := 27101057232025, N0 := 590373738400695725023444119412348310375, pe := [(5, 3), (7, 1), (23, 1), (97, 1), (12073, 1), (18133, 1), (88657, 1), (15581939493341200223, 1)], hprime := hprime_5557, heq := rfl },
  { C := 125067215, D := 65691648, P := 174333290639, Q := 165952463040, lo := 8967020, hi := 17934038, k := 2431508079455, N0 := 475387395025124331978020821564295158945, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (2390863756507276545769209754642267, 1)], hprime := hprime_5558, heq := rfl },
  { C := 125067215, D := 65691648, P := 194259238487, Q := 184920684480, lo := 897176, hi := 1794349, k := 27079968542375, N0 := 590270129069952358100938165556666184025, pe := [(5, 2), (7, 1), (23, 1), (57139, 1), (451657, 1), (968831, 1), (5865371353863882877, 1)], hprime := hprime_5559, heq := rfl },
  { C := 125067215, D := 65691648, P := 67627990667, Q := 64376934720, lo := 897776, hi := 1795549, k := 9421122754715, N0 := 71538595581604825187566148193660118885, pe := [(5, 1), (7, 1), (79, 2), (503, 1), (434418331668263, 1), (1498794375297239, 1)], hprime := hprime_5560, heq := rfl },
  { C := 125067215, D := 65691648, P := 10650036139, Q := 10138060800, lo := 897920, hi := 1795836, k := 1483398313915, N0 := 1774147014573218387088280653210454085, pe := [(5, 1), (7, 1), (173, 1), (293005287295329213391953865104947, 1)], hprime := hprime_5561, heq := rfl },
  { C := 125067215, D := 65691648, P := 131264709767, Q := 124954468800, lo := 897958, hi := 1795912, k := 18282531175895, N0 := 269515289197181150182719222591305368105, pe := [(5, 1), (7, 1), (15550326378486481, 1), (495194547482845956563, 1)], hprime := hprime_5562, heq := rfl },
  { C := 125067215, D := 65691648, P := 194235370993, Q := 184897964160, lo := 898045, hi := 1796087, k := 27050444376865, N0 := 590125091282153799963014452564077786335, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (647, 1), (30803, 1), (2829486012962715301564980659, 1)], hprime := hprime_5563, heq := rfl },
  { C := 125067215, D := 65691648, P := 10262063881, Q := 9768729600, lo := 8985717, hi := 17971431, k := 142832000185, N0 := 1647238309652568536353177314561663815, pe := [(5, 1), (7, 1), (80683, 1), (128351, 1), (2178571, 1), (2086101218732108363, 1)], hprime := hprime_5564, heq := rfl },
  { C := 125067215, D := 65691648, P := 8885126851, Q := 8457986880, lo := 8987484, hi := 17974965, k := 123642866515, N0 := 1234850186005785518158235788545856685, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (37, 1), (2879, 1), (10457, 1), (81006332969489348287891, 1)], hprime := hprime_5565, heq := rfl },
  { C := 125067215, D := 65691648, P := 6780376181, Q := 6454425600, lo := 898781, hi := 1797559, k := 943504771685, N0 := 719109490576874385662016806404732315, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (809, 1), (633379, 1), (38996159, 1), (1090388517047387, 1)], hprime := hprime_5566, heq := rfl },
  { C := 125067215, D := 65691648, P := 131254438529, Q := 124944691200, lo := 898781, hi := 1797560, k := 18264347468465, N0 := 269473112355758472390729462032641203535, pe := [(5, 1), (7, 1), (84629, 1), (205981, 1), (1326857117, 1), (332871692649673097, 1)], hprime := hprime_5567, heq := rfl },
  { C := 125067215, D := 65691648, P := 194214913141, Q := 184878489600, lo := 898791, hi := 1797580, k := 27025137949285, N0 := 590000787362479894573122705089699554715, pe := [(5, 1), (7, 1), (23, 1), (1783543, 1), (4654109, 1), (255170791, 1), (346023517231339, 1)], hprime := hprime_5568, heq := rfl },
  { C := 125067215, D := 65691648, P := 22752253697, Q := 21658492800, lo := 898903, hi := 1797803, k := 3165599024945, N0 := 8097226440269309783753681009429199055, pe := [(5, 1), (7, 1), (23, 1), (293, 1), (857, 1), (12071, 1), (300109, 1), (11057824483508476109, 1)], hprime := hprime_5569, heq := rfl },
  { C := 125067215, D := 65691648, P := 194194455289, Q := 184859015040, lo := 899539, hi := 1799075, k := 26999831521705, N0 := 589876496535870693943446348248492676695, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (2113, 1), (5175960007388875910197300630169, 1)], hprime := hprime_5570, heq := rfl },
  { C := 125067215, D := 65691648, P := 131244167291, Q := 124934913600, lo := 899607, hi := 1799210, k := 18246163761035, N0 := 269430938814751814527748993080337102965, pe := [(5, 1), (7, 1), (9241, 1), (14071, 1), (10568149, 1), (5601915569799044412341, 1)], hprime := hprime_5571, heq := rfl },
  { C := 125067215, D := 65691648, P := 7944906223, Q := 7562973600, lo := 899733, hi := 1799463, k := 1104382206655, N0 := 987336043723984201607448080905985345, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (47, 1), (57204273277, 1), (1531498758803453443, 1)], hprime := hprime_5572, heq := rfl },
  { C := 125067215, D := 65691648, P := 67621058551, Q := 64370335680, lo := 899899, hi := 1799794, k := 9397939295815, N0 := 71523930210793067250208966595839699385, pe := [(5, 1), (7, 1), (281, 1), (941, 1), (4793, 1), (7757, 1), (17467, 1), (11900572168790387473, 1)], hprime := hprime_5573, heq := rfl },
  { C := 125067215, D := 65691648, P := 194184226363, Q := 184849277760, lo := 899913, hi := 1799824, k := 26987178307915, N0 := 589814356032465357913688941315328495285, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (173, 1), (6947, 1), (8369, 1), (2511912406299724990833827, 1)], hprime := hprime_5574, heq := rfl },
  { C := 125067215, D := 65691648, P := 88900863463, Q := 84627164160, lo := 899996, hi := 1799988, k := 12354061205815, N0 := 123623034280540639849232205578973085385, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (95971846183, 1), (94126248105202373686387, 1)], hprime := hprime_5575, heq := rfl },
  { C := 125067215, D := 65691648, P := 9691544207, Q := 9225646080, lo := 900049, hi := 1800094, k := 1346701006175, N0 := 1469174571126039182704373991038872225, pe := [(5, 2), (7, 1), (19, 1), (353, 1), (43633, 1), (278887043377, 1), (102864053813621, 1)], hprime := hprime_5576, heq := rfl },
  { C := 125067215, D := 65691648, P := 194177407079, Q := 184842786240, lo := 900163, hi := 1800323, k := 26978742832055, N0 := 589772930848676342888325029836715062345, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (349, 1), (18223, 1), (8113068143, 1), (346317687359880529, 1)], hprime := hprime_5577, heq := rfl },
  { C := 125067215, D := 65691648, P := 194163768511, Q := 184829803200, lo := 900663, hi := 1801323, k := 26961871880335, N0 := 589690084845453214424335670423878647665, pe := [(5, 1), (7, 1), (23, 1), (21063451307, 1), (34777504228156533276755479, 1)], hprime := hprime_5578, heq := rfl },
  { C := 125067215, D := 65691648, P := 20618815663, Q := 19627614720, lo := 900725, hi := 1801448, k := 2862961928575, N0 := 6649896289947061597033993711194461825, pe := [(5, 2), (7, 1), (197, 1), (39726047232271, 1), (4855514358603000397, 1)], hprime := hprime_5579, heq := rfl },
  { C := 125067215, D := 65691648, P := 174323061713, Q := 165942725760, lo := 9013399, hi := 18026795, k := 2418854865665, N0 := 475331610113544431636150951149725537535, pe := [(5, 1), (7, 1), (23, 1), (89, 1), (229, 1), (28971789894042980088698550449327, 1)], hprime := hprime_5580, heq := rfl },
  { C := 125067215, D := 65691648, P := 131216777323, Q := 124908840000, lo := 901815, hi := 1803628, k := 18197673874555, N0 := 269318492174101268768290945949730925445, pe := [(5, 1), (7, 1), (7694814062117179107665455598563740727, 1)], hprime := hprime_5581, heq := rfl },
  { C := 125067215, D := 65691648, P := 88890528757, Q := 84617326080, lo := 901824, hi := 1803645, k := 12327581757925, N0 := 123594293371191826332175059467005480475, pe := [(5, 2), (7, 1), (103, 1), (58823992767497, 1), (116565128263672827787, 1)], hprime := hprime_5582, heq := rfl },
  { C := 125067215, D := 65691648, P := 131213353577, Q := 124905580800, lo := 902092, hi := 1804182, k := 18191612638745, N0 := 269304437994227960512863335861585185255, pe := [(5, 1), (7, 1), (13, 1), (191, 1), (223, 1), (383, 1), (2387569, 1), (328427243, 1), (46270053692557, 1)], hprime := hprime_5583, heq := rfl },
  { C := 125067215, D := 65691648, P := 174319652071, Q := 165939480000, lo := 9028966, hi := 18057929, k := 2414637127735, N0 := 475313015870410281786650738268934072265, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (6443863, 1), (1367611441621586340140124113, 1)], hprime := hprime_5584, heq := rfl },
  { C := 125067215, D := 65691648, P := 15181158437, Q := 14451360000, lo := 903142, hi := 1806280, k := 2102293217045, N0 := 3604933556745004608557342374071582955, pe := [(5, 1), (7, 2), (17, 1), (23, 1), (29, 1), (353, 1), (397, 1), (509, 1), (9311, 1), (931800673, 1), (2096785883, 1)], hprime := hprime_5585, heq := rfl },
  { C := 125067215, D := 65691648, P := 194081937103, Q := 184751904960, lo := 903676, hi := 1807349, k := 26860646170015, N0 := 589193131028051688069076493189792793185, pe := [(5, 1), (7, 1), (23, 1), (43649, 1), (3170437, 1), (5288936691439596074840809, 1)], hprime := hprime_5586, heq := rfl },
  { C := 125067215, D := 65691648, P := 194071708177, Q := 184742167680, lo := 904054, hi := 1808106, k := 26847992956225, N0 := 589131026530574290129911410497849834175, pe := [(5, 2), (7, 1), (23, 1), (3581, 1), (60668294677, 1), (673720716974939786231, 1)], hprime := hprime_5587, heq := rfl },
  { C := 125067215, D := 65691648, P := 8920640723, Q := 8491801920, lo := 904127, hi := 1808251, k := 1233987531875, N0 := 1244742550182879989300027968667290525, pe := [(5, 2), (7, 1), (17, 1), (37, 1), (41, 1), (275808079897382602615739372527, 1)], hprime := hprime_5588, heq := rfl },
  { C := 125067215, D := 65691648, P := 14255781959, Q := 13570468800, lo := 904148, hi := 1808292, k := 1971949790615, N0 := 3178846278545517460772611592580897385, pe := [(5, 1), (7, 1), (19, 1), (167, 1), (513972280321, 1), (55691858800677802567, 1)], hprime := hprime_5589, heq := rfl },
  { C := 125067215, D := 65691648, P := 88876749149, Q := 84604208640, lo := 904274, hi := 1808545, k := 12292275827405, N0 := 123555977356383902738936311245776882995, pe := [(5, 1), (7, 1), (509, 1), (222253507123831, 1), (31205368174620299683, 1)], hprime := hprime_5590, heq := rfl },
  { C := 125067215, D := 65691648, P := 24885487223, Q := 23689176000, lo := 904361, hi := 1808719, k := 3441505402055, N0 := 9686786647292601316926191976893317945, pe := [(5, 1), (7, 1), (37, 1), (647651, 1), (11549652712932545337544952221, 1)], hprime := hprime_5591, heq := rfl },
  { C := 125067215, D := 65691648, P := 131182539863, Q := 124876248000, lo := 904593, hi := 1809183, k := 18137061516455, N0 := 269177966877448285859061303100073843545, pe := [(5, 1), (7, 1), (631366139627, 1), (12181202904205423938701881, 1)], hprime := hprime_5592, heq := rfl },
  { C := 125067215, D := 65691648, P := 194041021399, Q := 184712955840, lo := 905191, hi := 1810380, k := 26810033314855, N0 := 588944732677739153452739248371777987545, pe := [(5, 1), (7, 1), (23, 1), (101, 1), (7243647164107240064605365578645569, 1)], hprime := hprime_5593, heq := rfl },
  { C := 125067215, D := 65691648, P := 6489728173, Q := 6177749760, lo := 905229, hi := 1810455, k := 896627860765, N0 := 658780068110412395268604868279966435, pe := [(5, 1), (7, 1), (13, 1), (495150106553, 1), (2924099707138745489069, 1)], hprime := hprime_5594, heq := rfl },
  { C := 125067215, D := 65691648, P := 51605067421, Q := 49124275200, lo := 905566, hi := 1811130, k := 7127155356685, N0 := 41655479429091600630101656197938531315, pe := [(5, 1), (7, 1), (13, 1), (571, 1), (28285342187, 1), (5668435318337983129709, 1)], hprime := hprime_5595, heq := rfl },
  { C := 125067215, D := 65691648, P := 194023973189, Q := 184696727040, lo := 905824, hi := 1811646, k := 26788944625205, N0 := 588841248822199207148964121417321333195, pe := [(5, 1), (7, 1), (23, 1), (227, 1), (599, 1), (72287220771131, 1), (74419738116130073, 1)], hprime := hprime_5596, heq := rfl },
  { C := 125067215, D := 65691648, P := 3679685507, Q := 3502793280, lo := 906107, hi := 1812211, k := 507896697875, N0 := 211791653971247526770003714409196525, pe := [(5, 2), (7, 1), (23, 1), (6435493, 1), (8176381275670134025638257, 1)], hprime := hprime_5597, heq := rfl },
  { C := 125067215, D := 65691648, P := 88866414443, Q := 84594370560, lo := 906121, hi := 1812239, k := 12265796379515, N0 := 123527244243520830866135335025901591685, pe := [(5, 1), (7, 1), (181, 1), (1861, 1), (10477791704481243661476172100351, 1)], hprime := hprime_5598, heq := rfl },
  { C := 125067215, D := 65691648, P := 29158942807, Q := 27757195200, lo := 906299, hi := 1812595, k := 4023875606695, N0 := 13299367452704590052377969360013289305, pe := [(5, 1), (7, 1), (16283615729137, 1), (23335230549577053198979, 1)], hprime := hprime_5599, heq := rfl }]
