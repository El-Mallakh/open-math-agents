-- fac_part_05.lean (t387): gap-table entries 2000..2399 (400 entries).
-- hprime_2000.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_2000 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (709, 1), (8419, 1), (356929, 1), (3231361376714429021925629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP709
  · exact FacP0.primeP8419
  · exact FacP4.primeP356929
  · exact FacP25.primeP3231361376714429021925629

private theorem hprime_2001 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (47, 1), (14593, 1), (131581, 1), (236527, 1), (381666413, 1), (15269280401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP1.primeP14593
  · exact FacP3.primeP131581
  · exact FacP4.primeP236527
  · exact FacP10.primeP381666413
  · exact FacP13.primeP15269280401

private theorem hprime_2002 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (211, 1), (1285373812314956866721827011935651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP211
  · exact FacP30.primeP1285373812314956866721827011935651

private theorem hprime_2003 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (401, 1), (119533651998612649277598063428311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP401
  · exact FacP29.primeP119533651998612649277598063428311

private theorem hprime_2004 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (116309155121474799368761619597886943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP116309155121474799368761619597886943

private theorem hprime_2005 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (593, 1), (10737961403533922365199874286573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP593
  · exact FacP29.primeP10737961403533922365199874286573

private theorem hprime_2006 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (4591, 1), (653601561079, 1), (5600810622351982679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP4591
  · exact FacP15.primeP653601561079
  · exact FacP22.primeP5600810622351982679

private theorem hprime_2007 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (113, 1), (557, 1), (4513, 1), (3265284361, 1), (1203636919239733123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP113
  · exact FacP0.primeP557
  · exact FacP0.primeP4513
  · exact FacP12.primeP3265284361
  · exact FacP21.primeP1203636919239733123

private theorem hprime_2008 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (37, 1), (85223, 1), (10155599, 1), (53080633, 1), (1223389472983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP37
  · exact FacP3.primeP85223
  · exact FacP8.primeP10155599
  · exact FacP9.primeP53080633
  · exact FacP15.primeP1223389472983

private theorem hprime_2009 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (990973, 1), (1976610557955703, 1), (3513754116918739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP990973
  · exact FacP19.primeP1976610557955703
  · exact FacP19.primeP3513754116918739

private theorem hprime_2010 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (205775466459571, 1), (1338991825973912197823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP18.primeP205775466459571
  · exact FacP23.primeP1338991825973912197823

private theorem hprime_2011 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (838158423711619, 1), (148335266369483161061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP18.primeP838158423711619
  · exact FacP23.primeP148335266369483161061

private theorem hprime_2012 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (101, 1), (524411, 1), (8725275359, 1), (145035899816043949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP101
  · exact FacP5.primeP524411
  · exact FacP13.primeP8725275359
  · exact FacP20.primeP145035899816043949

private theorem hprime_2013 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (8728943, 1), (19623673, 1), (279129380358541667699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP8.primeP8728943
  · exact FacP8.primeP19623673
  · exact FacP23.primeP279129380358541667699

private theorem hprime_2014 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (193, 1), (673, 1), (157271, 1), (254279, 1), (1324582431835692348037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP193
  · exact FacP0.primeP673
  · exact FacP3.primeP157271
  · exact FacP4.primeP254279
  · exact FacP23.primeP1324582431835692348037

private theorem hprime_2015 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (158981, 1), (894994607409935551787200146133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP158981
  · exact FacP28.primeP894994607409935551787200146133

private theorem hprime_2016 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (19, 1), (137029, 1), (293391737, 1), (1348363957, 1), (6646198561, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP3.primeP137029
  · exact FacP10.primeP293391737
  · exact FacP11.primeP1348363957
  · exact FacP12.primeP6646198561

private theorem hprime_2017 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (98377, 1), (5140297, 1), (253480152403, 1), (285135038887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP3.primeP98377
  · exact FacP7.primeP5140297
  · exact FacP14.primeP253480152403
  · exact FacP15.primeP285135038887

private theorem hprime_2018 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (40903, 1), (1058538825455328886034382353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP2.primeP40903
  · exact FacP27.primeP1058538825455328886034382353

private theorem hprime_2019 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (16651, 1), (226913, 1), (2152393, 1), (49654337, 1), (587340887519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP1.primeP16651
  · exact FacP4.primeP226913
  · exact FacP6.primeP2152393
  · exact FacP9.primeP49654337
  · exact FacP15.primeP587340887519

private theorem hprime_2020 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (15151025318539761384674281573676329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP30.primeP15151025318539761384674281573676329

private theorem hprime_2021 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 2), (2111, 1), (3659, 1), (2466521317779890396383560491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP2111
  · exact FacP0.primeP3659
  · exact FacP27.primeP2466521317779890396383560491

private theorem hprime_2022 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (37589, 1), (36669959, 1), (1520737782152423637097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP2.primeP37589
  · exact FacP9.primeP36669959
  · exact FacP23.primeP1520737782152423637097

private theorem hprime_2023 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (227, 1), (7487, 1), (313517, 1), (33763981, 1), (1656811021088581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP227
  · exact FacP0.primeP7487
  · exact FacP4.primeP313517
  · exact FacP9.primeP33763981
  · exact FacP19.primeP1656811021088581

private theorem hprime_2024 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (359, 1), (7621, 1), (5872687, 1), (38654476261969479467783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP359
  · exact FacP0.primeP7621
  · exact FacP7.primeP5872687
  · exact FacP24.primeP38654476261969479467783

private theorem hprime_2025 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (75223021, 1), (25022792191, 1), (3653290928436975227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP75223021
  · exact FacP13.primeP25022792191
  · exact FacP21.primeP3653290928436975227

private theorem hprime_2026 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1882195153458135003771614503611118831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP1882195153458135003771614503611118831

private theorem hprime_2027 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1151, 1), (539409553525228381501442035789523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1151
  · exact FacP30.primeP539409553525228381501442035789523

private theorem hprime_2028 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (25819, 1), (68086099, 1), (1583313089, 1), (4208592222227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP1.primeP25819
  · exact FacP9.primeP68086099
  · exact FacP11.primeP1583313089
  · exact FacP16.primeP4208592222227

private theorem hprime_2029 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (149, 1), (2593435563825276045588621323710247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP149
  · exact FacP30.primeP2593435563825276045588621323710247

private theorem hprime_2030 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (38839, 1), (8565343, 1), (9832656175472353585531651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP38839
  · exact FacP8.primeP8565343
  · exact FacP26.primeP9832656175472353585531651

private theorem hprime_2031 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1927704186702713881123259323816954081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP1927704186702713881123259323816954081

private theorem hprime_2032 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (127, 1), (4414843, 1), (124213569917, 1), (494352849418643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP127
  · exact FacP7.primeP4414843
  · exact FacP14.primeP124213569917
  · exact FacP18.primeP494352849418643

private theorem hprime_2033 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (1326137, 1), (1203034387, 1), (72888979226100271891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1326137
  · exact FacP11.primeP1203034387
  · exact FacP22.primeP72888979226100271891

private theorem hprime_2034 : ∀ q e, (q, e) ∈ [(7, 1), (13, 1), (151, 1), (1632556239839613697743425704571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP151
  · exact FacP28.primeP1632556239839613697743425704571

private theorem hprime_2035 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1699, 1), (5325484657, 1), (68592359720411612446331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1699
  · exact FacP12.primeP5325484657
  · exact FacP24.primeP68592359720411612446331

private theorem hprime_2036 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (563, 1), (33091, 1), (272779863469, 1), (24422747459454829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP563
  · exact FacP2.primeP33091
  · exact FacP15.primeP272779863469
  · exact FacP20.primeP24422747459454829

private theorem hprime_2037 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 2), (257, 1), (6659, 1), (17909048897, 1), (48302359139425739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP257
  · exact FacP0.primeP6659
  · exact FacP13.primeP17909048897
  · exact FacP20.primeP48302359139425739

private theorem hprime_2038 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (227, 1), (877, 1), (134983252112386269273707109083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP227
  · exact FacP0.primeP877
  · exact FacP28.primeP134983252112386269273707109083

private theorem hprime_2039 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (659101, 1), (941118391665599919284974268737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP659101
  · exact FacP28.primeP941118391665599919284974268737

private theorem hprime_2040 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (179, 1), (337, 1), (4137555650941, 1), (27528613102298150509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP179
  · exact FacP0.primeP337
  · exact FacP16.primeP4137555650941
  · exact FacP22.primeP27528613102298150509

private theorem hprime_2041 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (620268398585881189244792453483574623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP620268398585881189244792453483574623

private theorem hprime_2042 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (641, 1), (2543, 1), (1269669571, 1), (3022850179, 1), (4203369013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP641
  · exact FacP0.primeP2543
  · exact FacP11.primeP1269669571
  · exact FacP12.primeP3022850179
  · exact FacP12.primeP4203369013

private theorem hprime_2043 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (411716647499, 1), (88599820941211635291473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP15.primeP411716647499
  · exact FacP24.primeP88599820941211635291473

private theorem hprime_2044 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (181, 1), (5043305271757, 1), (57050762755481600309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP181
  · exact FacP16.primeP5043305271757
  · exact FacP22.primeP57050762755481600309

private theorem hprime_2045 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 2), (44263, 1), (1291058177, 1), (415917010119340103903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP2.primeP44263
  · exact FacP11.primeP1291058177
  · exact FacP23.primeP415917010119340103903

private theorem hprime_2046 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (511509271193, 1), (1212114900060405084214973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP15.primeP511509271193
  · exact FacP25.primeP1212114900060405084214973

private theorem hprime_2047 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1511, 1), (623411059, 1), (658125310064155997346623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1511
  · exact FacP11.primeP623411059
  · exact FacP25.primeP658125310064155997346623

private theorem hprime_2048 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (187281664136124575228742754802741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP29.primeP187281664136124575228742754802741

private theorem hprime_2049 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3761, 1), (52253, 1), (1174783, 1), (2684576936014128363037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP3761
  · exact FacP2.primeP52253
  · exact FacP6.primeP1174783
  · exact FacP23.primeP2684576936014128363037

private theorem hprime_2050 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (436231, 1), (30228535412671251581010737857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP5.primeP436231
  · exact FacP28.primeP30228535412671251581010737857

private theorem hprime_2051 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (109, 1), (149, 1), (3259, 1), (536609, 1), (76845793, 1), (8878742498069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP109
  · exact FacP0.primeP149
  · exact FacP0.primeP3259
  · exact FacP5.primeP536609
  · exact FacP9.primeP76845793
  · exact FacP16.primeP8878742498069

private theorem hprime_2052 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (2815899008976194980956089075666767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP30.primeP2815899008976194980956089075666767

private theorem hprime_2053 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (1217, 1), (3443406005270083473607803661099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP1217
  · exact FacP29.primeP3443406005270083473607803661099

private theorem hprime_2054 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (2111, 1), (624422321, 1), (1680223087, 1), (5278242593237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP2111
  · exact FacP11.primeP624422321
  · exact FacP11.primeP1680223087
  · exact FacP16.primeP5278242593237

private theorem hprime_2055 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (38167, 1), (352853, 1), (27530861471505579988671911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP38167
  · exact FacP4.primeP352853
  · exact FacP26.primeP27530861471505579988671911

private theorem hprime_2056 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (199, 1), (229, 1), (8699, 1), (11605981, 1), (38353537, 1), (19371857599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP199
  · exact FacP0.primeP229
  · exact FacP0.primeP8699
  · exact FacP8.primeP11605981
  · exact FacP9.primeP38353537
  · exact FacP13.primeP19371857599

private theorem hprime_2057 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (101, 1), (227, 1), (421, 1), (259810340746719250967265011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP0.primeP227
  · exact FacP0.primeP421
  · exact FacP27.primeP259810340746719250967265011

private theorem hprime_2058 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 3), (199, 1), (74761, 1), (78695354940537296513692067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP199
  · exact FacP3.primeP74761
  · exact FacP26.primeP78695354940537296513692067

private theorem hprime_2059 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (311, 1), (696937, 1), (8752123417, 1), (65289874541115041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP311
  · exact FacP5.primeP696937
  · exact FacP13.primeP8752123417
  · exact FacP20.primeP65289874541115041

private theorem hprime_2060 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (991147, 1), (549904111, 1), (206697786750079865129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP5.primeP991147
  · exact FacP11.primeP549904111
  · exact FacP23.primeP206697786750079865129

private theorem hprime_2061 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (572687, 1), (903701, 1), (10268365463, 1), (3149113282969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP5.primeP572687
  · exact FacP5.primeP903701
  · exact FacP13.primeP10268365463
  · exact FacP16.primeP3149113282969

private theorem hprime_2062 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (587, 1), (613, 1), (617, 1), (288823531944079394969939459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP587
  · exact FacP0.primeP613
  · exact FacP0.primeP617
  · exact FacP27.primeP288823531944079394969939459

private theorem hprime_2063 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (127, 1), (653, 1), (1809539, 1), (506577121, 1), (12314129813213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP127
  · exact FacP0.primeP653
  · exact FacP6.primeP1809539
  · exact FacP11.primeP506577121
  · exact FacP16.primeP12314129813213

private theorem hprime_2064 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (43783, 1), (565659007089481554974056742611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP43783
  · exact FacP28.primeP565659007089481554974056742611

private theorem hprime_2065 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (11383, 1), (114671, 1), (14117093, 1), (2132927239187104411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP11383
  · exact FacP3.primeP114671
  · exact FacP8.primeP14117093
  · exact FacP21.primeP2132927239187104411

private theorem hprime_2066 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (163, 1), (33023, 1), (42281, 1), (972577527634373671729889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP163
  · exact FacP2.primeP33023
  · exact FacP2.primeP42281
  · exact FacP25.primeP972577527634373671729889

private theorem hprime_2067 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2087, 1), (296638835966048611433643616372229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2087
  · exact FacP29.primeP296638835966048611433643616372229

private theorem hprime_2068 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (563, 1), (863, 1), (1568579, 1), (812191612645446926348317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP563
  · exact FacP0.primeP863
  · exact FacP6.primeP1568579
  · exact FacP25.primeP812191612645446926348317

private theorem hprime_2069 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (593, 1), (11569980022392222730698236939557271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP593
  · exact FacP30.primeP11569980022392222730698236939557271

private theorem hprime_2070 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (163, 1), (443, 1), (342642041351, 1), (1891538450331818317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP163
  · exact FacP0.primeP443
  · exact FacP15.primeP342642041351
  · exact FacP21.primeP1891538450331818317

private theorem hprime_2071 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (550973, 1), (1880401, 1), (75462571519, 1), (41777406347813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP550973
  · exact FacP6.primeP1880401
  · exact FacP14.primeP75462571519
  · exact FacP17.primeP41777406347813

private theorem hprime_2072 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (17417, 1), (669241, 1), (7521080259758114584081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP1.primeP17417
  · exact FacP5.primeP669241
  · exact FacP24.primeP7521080259758114584081

private theorem hprime_2073 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (66905173, 1), (449458201, 1), (1924805383, 1), (10692155983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP66905173
  · exact FacP11.primeP449458201
  · exact FacP12.primeP1924805383
  · exact FacP13.primeP10692155983

private theorem hprime_2074 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (738137639, 1), (28910072010397452099809093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP11.primeP738137639
  · exact FacP26.primeP28910072010397452099809093

private theorem hprime_2075 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 2), (701, 1), (1123, 1), (80369, 1), (79960254719, 1), (81818145509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP701
  · exact FacP0.primeP1123
  · exact FacP3.primeP80369
  · exact FacP14.primeP79960254719
  · exact FacP14.primeP81818145509

private theorem hprime_2076 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (67, 1), (88729, 1), (1916217109, 1), (16130218557961063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP67
  · exact FacP3.primeP88729
  · exact FacP12.primeP1916217109
  · exact FacP20.primeP16130218557961063

private theorem hprime_2077 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (47, 1), (2557, 1), (47309, 1), (39649133653, 1), (30319699181389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP2557
  · exact FacP2.primeP47309
  · exact FacP13.primeP39649133653
  · exact FacP17.primeP30319699181389

private theorem hprime_2078 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (9907, 1), (692310820858603523340369187594057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP9907
  · exact FacP30.primeP692310820858603523340369187594057

private theorem hprime_2079 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4721856059, 1), (4921935486083031355529917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP12.primeP4721856059
  · exact FacP26.primeP4921935486083031355529917

private theorem hprime_2080 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (89, 1), (218711, 1), (538628480483163640102961609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP89
  · exact FacP4.primeP218711
  · exact FacP27.primeP538628480483163640102961609

private theorem hprime_2081 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (83, 1), (2205661669, 1), (70367237911, 1), (50698062185593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP83
  · exact FacP12.primeP2205661669
  · exact FacP14.primeP70367237911
  · exact FacP17.primeP50698062185593

private theorem hprime_2082 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (47576469250620184057123333151098121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP30.primeP47576469250620184057123333151098121

private theorem hprime_2083 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (563, 1), (797, 1), (77849, 1), (16638893865123826012522361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP563
  · exact FacP0.primeP797
  · exact FacP3.primeP77849
  · exact FacP26.primeP16638893865123826012522361

private theorem hprime_2084 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1612727, 1), (172319233, 1), (6927071262401496797281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP1612727
  · exact FacP10.primeP172319233
  · exact FacP24.primeP6927071262401496797281

private theorem hprime_2085 : ∀ q e, (q, e) ∈ [(5, 1), (19, 1), (23, 1), (41, 1), (38799471765479638864644138197233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP29.primeP38799471765479638864644138197233

private theorem hprime_2086 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29383, 1), (3446789, 1), (35455101257, 1), (172205252273651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP29383
  · exact FacP7.primeP3446789
  · exact FacP13.primeP35455101257
  · exact FacP18.primeP172205252273651

private theorem hprime_2087 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (19, 1), (29, 1), (113, 1), (20249, 1), (1751194499191, 1), (182666244917549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP113
  · exact FacP1.primeP20249
  · exact FacP15.primeP1751194499191
  · exact FacP18.primeP182666244917549

private theorem hprime_2088 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (2942692271889718170300890200401083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP30.primeP2942692271889718170300890200401083

private theorem hprime_2089 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (53, 1), (281, 1), (110573, 1), (974089, 1), (709259843796992082223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP3.primeP110573
  · exact FacP5.primeP974089
  · exact FacP23.primeP709259843796992082223

private theorem hprime_2090 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (18283833517, 1), (357667010242624894177988143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP18283833517
  · exact FacP27.primeP357667010242624894177988143

private theorem hprime_2091 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (233, 1), (12217184383, 1), (7488211213347889334467, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP233
  · exact FacP13.primeP12217184383
  · exact FacP24.primeP7488211213347889334467

private theorem hprime_2092 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (227, 1), (677, 1), (11251, 1), (4751741, 1), (651824805829217, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP227
  · exact FacP0.primeP677
  · exact FacP1.primeP11251
  · exact FacP7.primeP4751741
  · exact FacP18.primeP651824805829217

private theorem hprime_2093 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (71, 1), (3677, 1), (183203922462379428116196404173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP71
  · exact FacP0.primeP3677
  · exact FacP28.primeP183203922462379428116196404173

private theorem hprime_2094 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (607, 1), (164657090443, 1), (68574402144244368589157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP607
  · exact FacP14.primeP164657090443
  · exact FacP24.primeP68574402144244368589157

private theorem hprime_2095 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (54787, 1), (3731009, 1), (249531539, 1), (134355010400039197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP54787
  · exact FacP7.primeP3731009
  · exact FacP10.primeP249531539
  · exact FacP20.primeP134355010400039197

private theorem hprime_2096 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (311, 1), (97169181911374542826488410055503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP311
  · exact FacP29.primeP97169181911374542826488410055503

private theorem hprime_2097 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (119267, 1), (1036088733654622922116757948933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP119267
  · exact FacP28.primeP1036088733654622922116757948933

private theorem hprime_2098 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (181, 1), (739, 1), (6397, 1), (3814208439095706901505538257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP181
  · exact FacP0.primeP739
  · exact FacP0.primeP6397
  · exact FacP27.primeP3814208439095706901505538257

private theorem hprime_2099 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (326831, 1), (38911919, 1), (1446045607, 1), (33594342923929, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP326831
  · exact FacP9.primeP38911919
  · exact FacP11.primeP1446045607
  · exact FacP17.primeP33594342923929

private theorem hprime_2100 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (32781211, 1), (731264802419, 1), (906067164404321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP32781211
  · exact FacP15.primeP731264802419
  · exact FacP18.primeP906067164404321

private theorem hprime_2101 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (19, 1), (23, 1), (3217, 1), (842655192136860332016183431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP3217
  · exact FacP27.primeP842655192136860332016183431

private theorem hprime_2102 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (7589, 1), (806658639516281, 1), (1255329729756653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP7589
  · exact FacP18.primeP806658639516281
  · exact FacP19.primeP1255329729756653

private theorem hprime_2103 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (281, 1), (653, 1), (1171263266317, 1), (5203192234896749767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP281
  · exact FacP0.primeP653
  · exact FacP15.primeP1171263266317
  · exact FacP22.primeP5203192234896749767

private theorem hprime_2104 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (31, 1), (43, 1), (44667503, 1), (15712671626932674798359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP43
  · exact FacP9.primeP44667503
  · exact FacP24.primeP15712671626932674798359

private theorem hprime_2105 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3079, 1), (6465677, 1), (19324863199, 1), (1605453163896217, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP3079
  · exact FacP7.primeP6465677
  · exact FacP13.primeP19324863199
  · exact FacP19.primeP1605453163896217

private theorem hprime_2106 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (33203, 1), (129919, 1), (1538843993, 1), (289847987462270521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP33203
  · exact FacP3.primeP129919
  · exact FacP11.primeP1538843993
  · exact FacP21.primeP289847987462270521

private theorem hprime_2107 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (41, 1), (137, 1), (167747, 1), (576161, 1), (953832541, 1), (62598279101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP137
  · exact FacP4.primeP167747
  · exact FacP5.primeP576161
  · exact FacP11.primeP953832541
  · exact FacP14.primeP62598279101

private theorem hprime_2108 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (173, 1), (3568963821457341072512064285622891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP173
  · exact FacP30.primeP3568963821457341072512064285622891

private theorem hprime_2109 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (149, 1), (219632885671, 1), (9098785486485747750793, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP149
  · exact FacP14.primeP219632885671
  · exact FacP24.primeP9098785486485747750793

private theorem hprime_2110 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (1457080428404413, 1), (4687221688718243237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP19.primeP1457080428404413
  · exact FacP22.primeP4687221688718243237

private theorem hprime_2111 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (63887777, 1), (51063539803186366464464818013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP63887777
  · exact FacP28.primeP51063539803186366464464818013

private theorem hprime_2112 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (41, 1), (1823, 1), (5399941, 1), (27167813, 1), (3311631717835351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP1823
  · exact FacP7.primeP5399941
  · exact FacP8.primeP27167813
  · exact FacP19.primeP3311631717835351

private theorem hprime_2113 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (72493, 1), (944179, 1), (9018579726391729048928957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP72493
  · exact FacP5.primeP944179
  · exact FacP26.primeP9018579726391729048928957

private theorem hprime_2114 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (229, 1), (2210233, 1), (9469301, 1), (128779651676216460481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP229
  · exact FacP6.primeP2210233
  · exact FacP8.primeP9469301
  · exact FacP23.primeP128779651676216460481

private theorem hprime_2115 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (821101, 1), (27064429439, 1), (23701946658319924697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP5.primeP821101
  · exact FacP13.primeP27064429439
  · exact FacP22.primeP23701946658319924697

private theorem hprime_2116 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (101, 1), (251, 1), (17903, 1), (39541, 1), (6877811942351324215799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP0.primeP251
  · exact FacP1.primeP17903
  · exact FacP2.primeP39541
  · exact FacP24.primeP6877811942351324215799

private theorem hprime_2117 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (47, 1), (79, 1), (101, 1), (942847702109, 1), (349018050892565389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP79
  · exact FacP0.primeP101
  · exact FacP15.primeP942847702109
  · exact FacP21.primeP349018050892565389

private theorem hprime_2118 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (947, 1), (1205653, 1), (114264494667598252786770293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP947
  · exact FacP6.primeP1205653
  · exact FacP26.primeP114264494667598252786770293

private theorem hprime_2119 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2393, 1), (8296258474301773, 1), (57275602759301963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2393
  · exact FacP19.primeP8296258474301773
  · exact FacP20.primeP57275602759301963

private theorem hprime_2120 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (43, 1), (2521, 1), (3463, 1), (17509, 1), (260539, 1), (3616477, 1), (348264673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP43
  · exact FacP0.primeP2521
  · exact FacP0.primeP3463
  · exact FacP1.primeP17509
  · exact FacP4.primeP260539
  · exact FacP7.primeP3616477
  · exact FacP10.primeP348264673

private theorem hprime_2121 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (5851, 1), (758523211, 1), (138992205385494480496487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP5851
  · exact FacP11.primeP758523211
  · exact FacP25.primeP138992205385494480496487

private theorem hprime_2122 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (2203, 1), (1150750169221, 1), (1414139203674610667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP2203
  · exact FacP15.primeP1150750169221
  · exact FacP21.primeP1414139203674610667

private theorem hprime_2123 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31431093504817, 1), (61188785424536410439333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP17.primeP31431093504817
  · exact FacP24.primeP61188785424536410439333

private theorem hprime_2124 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (127, 1), (118066664731, 1), (456406188518784278046047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP127
  · exact FacP14.primeP118066664731
  · exact FacP25.primeP456406188518784278046047

private theorem hprime_2125 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 2), (653, 1), (131489, 1), (3002003153499961487437177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP653
  · exact FacP3.primeP131489
  · exact FacP25.primeP3002003153499961487437177

private theorem hprime_2126 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (79, 1), (47951, 1), (316753, 1), (2336473, 1), (3804707, 1), (1344344653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP79
  · exact FacP2.primeP47951
  · exact FacP4.primeP316753
  · exact FacP6.primeP2336473
  · exact FacP7.primeP3804707
  · exact FacP11.primeP1344344653

private theorem hprime_2127 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (360088102234065021183382016243060851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP30.primeP360088102234065021183382016243060851

private theorem hprime_2128 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (24504551, 1), (25157069774365979741857965239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP24504551
  · exact FacP28.primeP25157069774365979741857965239

private theorem hprime_2129 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (258929933599, 1), (2380535491665891156702073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP15.primeP258929933599
  · exact FacP25.primeP2380535491665891156702073

private theorem hprime_2130 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (347, 1), (7819617733, 1), (227156566113465283171663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP347
  · exact FacP12.primeP7819617733
  · exact FacP25.primeP227156566113465283171663

private theorem hprime_2131 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (22367, 1), (1166774940173, 1), (366043330449547111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP1.primeP22367
  · exact FacP15.primeP1166774940173
  · exact FacP21.primeP366043330449547111

private theorem hprime_2132 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (46489, 1), (31892997307, 1), (37908095509, 1), (121706215381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP46489
  · exact FacP13.primeP31892997307
  · exact FacP13.primeP37908095509
  · exact FacP14.primeP121706215381

private theorem hprime_2133 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6840159470594534962331701987674516833, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP6840159470594534962331701987674516833

private theorem hprime_2134 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (122391679, 1), (14750118815389, 1), (1064991695067701, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP122391679
  · exact FacP17.primeP14750118815389
  · exact FacP18.primeP1064991695067701

private theorem hprime_2135 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (50839, 1), (12121141382496330788525048419091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP50839
  · exact FacP29.primeP12121141382496330788525048419091

private theorem hprime_2136 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (167, 1), (181, 1), (107453, 1), (975711438896061428543727937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP167
  · exact FacP0.primeP181
  · exact FacP3.primeP107453
  · exact FacP27.primeP975711438896061428543727937

private theorem hprime_2137 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3767, 1), (13147, 1), (32611, 1), (81551, 1), (2325671, 1), (1896745156981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP3767
  · exact FacP1.primeP13147
  · exact FacP2.primeP32611
  · exact FacP3.primeP81551
  · exact FacP6.primeP2325671
  · exact FacP16.primeP1896745156981

private theorem hprime_2138 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (673, 1), (719, 1), (5897, 1), (3744545608717, 1), (10845452691833, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP0.primeP673
  · exact FacP0.primeP719
  · exact FacP0.primeP5897
  · exact FacP16.primeP3744545608717
  · exact FacP16.primeP10845452691833

private theorem hprime_2139 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (934854204201900532699479517115771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP30.primeP934854204201900532699479517115771

private theorem hprime_2140 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (1155650059, 1), (4358789789, 1), (79837819560584681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP11.primeP1155650059
  · exact FacP12.primeP4358789789
  · exact FacP20.primeP79837819560584681

private theorem hprime_2141 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (39227, 1), (241486444558704838513859142509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP2.primeP39227
  · exact FacP28.primeP241486444558704838513859142509

private theorem hprime_2142 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (298871791733614362471583956223859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP29.primeP298871791733614362471583956223859

private theorem hprime_2143 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (37, 1), (49427019648613665224799570765601, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP37
  · exact FacP29.primeP49427019648613665224799570765601

private theorem hprime_2144 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1063, 1), (885839, 1), (653662246724133771539142697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1063
  · exact FacP5.primeP885839
  · exact FacP27.primeP653662246724133771539142697

private theorem hprime_2145 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (167, 1), (649580760911, 1), (5673380579076485956991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP167
  · exact FacP15.primeP649580760911
  · exact FacP24.primeP5673380579076485956991

private theorem hprime_2146 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (208111, 1), (240007, 1), (32126153, 1), (5118330948307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP4.primeP208111
  · exact FacP4.primeP240007
  · exact FacP9.primeP32126153
  · exact FacP16.primeP5118330948307

private theorem hprime_2147 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (144737849139877328753922641516744317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP30.primeP144737849139877328753922641516744317

private theorem hprime_2148 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (1213908715745021, 1), (10785106717317999931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP19.primeP1213908715745021
  · exact FacP22.primeP10785106717317999931

private theorem hprime_2149 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (461, 1), (21348843641, 1), (3677625385038194893399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP461
  · exact FacP13.primeP21348843641
  · exact FacP24.primeP3677625385038194893399

private theorem hprime_2150 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (47, 1), (55647731691387853, 1), (200954002480226591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP47
  · exact FacP20.primeP55647731691387853
  · exact FacP20.primeP200954002480226591

private theorem hprime_2151 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (582887, 1), (34047445095449662657242830161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP582887
  · exact FacP28.primeP34047445095449662657242830161

private theorem hprime_2152 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (197, 1), (4237052321, 1), (7438141397, 1), (1100441101106071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP197
  · exact FacP12.primeP4237052321
  · exact FacP12.primeP7438141397
  · exact FacP18.primeP1100441101106071

private theorem hprime_2153 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (133723, 1), (152909, 1), (2344379, 1), (996112120219247617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP133723
  · exact FacP3.primeP152909
  · exact FacP6.primeP2344379
  · exact FacP21.primeP996112120219247617

private theorem hprime_2154 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (79, 1), (1530044167, 1), (75960176987844661122749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP79
  · exact FacP11.primeP1530044167
  · exact FacP24.primeP75960176987844661122749

private theorem hprime_2155 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (21944789, 1), (600037909, 1), (7374020323, 1), (70355613137, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP21944789
  · exact FacP11.primeP600037909
  · exact FacP12.primeP7374020323
  · exact FacP14.primeP70355613137

private theorem hprime_2156 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (11689, 1), (44577443018219, 1), (2180424361546027673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP11689
  · exact FacP17.primeP44577443018219
  · exact FacP21.primeP2180424361546027673

private theorem hprime_2157 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (1112513, 1), (8729551632073, 1), (212427457515263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP6.primeP1112513
  · exact FacP16.primeP8729551632073
  · exact FacP18.primeP212427457515263

private theorem hprime_2158 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (884761454424179, 1), (335687444130639913901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP18.primeP884761454424179
  · exact FacP23.primeP335687444130639913901

private theorem hprime_2159 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (2339, 1), (1637549, 1), (7881670306018565056604299, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP2339
  · exact FacP6.primeP1637549
  · exact FacP26.primeP7881670306018565056604299

private theorem hprime_2160 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (89, 1), (5227208486261009187640078745093479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP30.primeP5227208486261009187640078745093479

private theorem hprime_2161 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (367, 1), (7232911529, 1), (687756991358216276801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP367
  · exact FacP12.primeP7232911529
  · exact FacP23.primeP687756991358216276801

private theorem hprime_2162 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (43, 1), (197, 1), (3797, 1), (25981242421860816548869129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP197
  · exact FacP0.primeP3797
  · exact FacP26.primeP25981242421860816548869129

private theorem hprime_2163 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (229, 1), (491, 1), (49638792165031, 1), (1296139104037937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP229
  · exact FacP0.primeP491
  · exact FacP17.primeP49638792165031
  · exact FacP19.primeP1296139104037937

private theorem hprime_2164 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (307, 1), (441839, 1), (876499955200396647121768199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP307
  · exact FacP5.primeP441839
  · exact FacP27.primeP876499955200396647121768199

private theorem hprime_2165 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1931, 1), (9283, 1), (176301247181628661549554433003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1931
  · exact FacP0.primeP9283
  · exact FacP28.primeP176301247181628661549554433003

private theorem hprime_2166 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1427, 1), (2861, 1), (1672734518353302088328099323801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1427
  · exact FacP0.primeP2861
  · exact FacP28.primeP1672734518353302088328099323801

private theorem hprime_2167 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1670287, 1), (1669229405970447913633219697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1670287
  · exact FacP27.primeP1669229405970447913633219697

private theorem hprime_2168 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (51031, 1), (63601, 1), (23645603, 1), (1601857210220576081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP51031
  · exact FacP2.primeP63601
  · exact FacP8.primeP23645603
  · exact FacP21.primeP1601857210220576081

private theorem hprime_2169 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (76369, 1), (9851824582423, 1), (772064418049672387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP76369
  · exact FacP16.primeP9851824582423
  · exact FacP21.primeP772064418049672387

private theorem hprime_2170 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (45410095637, 1), (3366872366677, 1), (4020035129573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP14.primeP45410095637
  · exact FacP16.primeP3366872366677
  · exact FacP16.primeP4020035129573

private theorem hprime_2171 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (12241, 1), (5999921, 1), (44322082288412173370625587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP12241
  · exact FacP7.primeP5999921
  · exact FacP26.primeP44322082288412173370625587

private theorem hprime_2172 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (54503, 1), (53638133, 1), (11062705183596785101153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP2.primeP54503
  · exact FacP9.primeP53638133
  · exact FacP24.primeP11062705183596785101153

private theorem hprime_2173 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1501542844049, 1), (31786860433426309024573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP15.primeP1501542844049
  · exact FacP24.primeP31786860433426309024573

private theorem hprime_2174 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (146681, 1), (3810083, 1), (6638105711, 1), (7201318963721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP146681
  · exact FacP7.primeP3810083
  · exact FacP12.primeP6638105711
  · exact FacP16.primeP7201318963721

private theorem hprime_2175 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (103, 1), (25043475827, 1), (50474925470567956616281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP103
  · exact FacP13.primeP25043475827
  · exact FacP24.primeP50474925470567956616281

private theorem hprime_2176 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (173, 1), (2089819486591, 1), (339834552275629588937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP173
  · exact FacP16.primeP2089819486591
  · exact FacP23.primeP339834552275629588937

private theorem hprime_2177 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (20441, 1), (298141297, 1), (15323183851, 1), (101186479627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP1.primeP20441
  · exact FacP10.primeP298141297
  · exact FacP13.primeP15323183851
  · exact FacP14.primeP101186479627

private theorem hprime_2178 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (44971, 1), (7884229051, 1), (1732077730471980380623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP44971
  · exact FacP12.primeP7884229051
  · exact FacP23.primeP1732077730471980380623

private theorem hprime_2179 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (8025501101, 1), (1826335462687, 1), (11352411257567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP12.primeP8025501101
  · exact FacP16.primeP1826335462687
  · exact FacP16.primeP11352411257567

private theorem hprime_2180 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (41, 1), (4861, 1), (257627, 1), (5270010752105408172811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP41
  · exact FacP0.primeP4861
  · exact FacP4.primeP257627
  · exact FacP24.primeP5270010752105408172811

private theorem hprime_2181 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (509, 1), (38012014158638460438687499151333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP509
  · exact FacP29.primeP38012014158638460438687499151333

private theorem hprime_2182 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6821998884296075304004505262501193601, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP6821998884296075304004505262501193601

private theorem hprime_2183 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (43, 1), (15133303412917479884588848304821721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP30.primeP15133303412917479884588848304821721

private theorem hprime_2184 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (307, 1), (62731, 1), (95101, 1), (647531, 1), (5751713809689229379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP307
  · exact FacP2.primeP62731
  · exact FacP3.primeP95101
  · exact FacP5.primeP647531
  · exact FacP22.primeP5751713809689229379

private theorem hprime_2185 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (89, 1), (829, 1), (155291, 1), (753799, 1), (789756212401551144131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP0.primeP829
  · exact FacP3.primeP155291
  · exact FacP5.primeP753799
  · exact FacP23.primeP789756212401551144131

private theorem hprime_2186 : ∀ q e, (q, e) ∈ [(7, 1), (23, 1), (83, 1), (1074259, 1), (144691231, 1), (234371782191479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP83
  · exact FacP6.primeP1074259
  · exact FacP10.primeP144691231
  · exact FacP18.primeP234371782191479

private theorem hprime_2187 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (641, 1), (1082615293, 1), (22793771807, 1), (38796647535887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP641
  · exact FacP11.primeP1082615293
  · exact FacP13.primeP22793771807
  · exact FacP17.primeP38796647535887

private theorem hprime_2188 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (61, 1), (7741, 1), (3287024825465387036370998033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP61
  · exact FacP0.primeP7741
  · exact FacP27.primeP3287024825465387036370998033

private theorem hprime_2189 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (331, 1), (18059, 1), (18743, 1), (417133, 1), (4233169, 1), (127640943289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP331
  · exact FacP1.primeP18059
  · exact FacP1.primeP18743
  · exact FacP5.primeP417133
  · exact FacP7.primeP4233169
  · exact FacP14.primeP127640943289

private theorem hprime_2190 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (17299, 1), (45455933, 1), (154803821, 1), (5040991920825187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP17299
  · exact FacP9.primeP45455933
  · exact FacP10.primeP154803821
  · exact FacP19.primeP5040991920825187

private theorem hprime_2191 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (179, 1), (1724819, 1), (538749398072023527354882517, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP179
  · exact FacP6.primeP1724819
  · exact FacP27.primeP538749398072023527354882517

private theorem hprime_2192 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (106507379863, 1), (133971092274860077329283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP14.primeP106507379863
  · exact FacP25.primeP133971092274860077329283

private theorem hprime_2193 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (32497, 1), (258724918681, 1), (4251518422161065767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP2.primeP32497
  · exact FacP15.primeP258724918681
  · exact FacP21.primeP4251518422161065767

private theorem hprime_2194 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (71, 1), (841933, 1), (71430199, 1), (143689438340519735869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP5.primeP841933
  · exact FacP9.primeP71430199
  · exact FacP23.primeP143689438340519735869

private theorem hprime_2195 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (4993, 1), (1538319889841057920872615889099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP4993
  · exact FacP28.primeP1538319889841057920872615889099

private theorem hprime_2196 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (79331936716983201278403265106548207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP30.primeP79331936716983201278403265106548207

private theorem hprime_2197 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (79, 1), (13723, 1), (9376753, 1), (670307148999567433763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP79
  · exact FacP1.primeP13723
  · exact FacP8.primeP9376753
  · exact FacP23.primeP670307148999567433763

private theorem hprime_2198 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (89923, 1), (272792087268157294833750262451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP89923
  · exact FacP28.primeP272792087268157294833750262451

private theorem hprime_2199 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (44657, 1), (1715603, 1), (2321880481487541399419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP2.primeP44657
  · exact FacP6.primeP1715603
  · exact FacP23.primeP2321880481487541399419

private theorem hprime_2200 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (179, 1), (44838456382381, 1), (10396363384018578493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP179
  · exact FacP17.primeP44838456382381
  · exact FacP22.primeP10396363384018578493

private theorem hprime_2201 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (5981, 1), (18747997368038840224564976584229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP5981
  · exact FacP29.primeP18747997368038840224564976584229

private theorem hprime_2202 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6563608135375826049061325021740688141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP6563608135375826049061325021740688141

private theorem hprime_2203 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6815572798806961352085475827141785623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP6815572798806961352085475827141785623

private theorem hprime_2204 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8256759481, 1), (11574060895030175859205879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP8256759481
  · exact FacP26.primeP11574060895030175859205879

private theorem hprime_2205 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (160406977, 1), (21985746551, 1), (28638413509154767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP10.primeP160406977
  · exact FacP13.primeP21985746551
  · exact FacP20.primeP28638413509154767

private theorem hprime_2206 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (83, 1), (82223, 1), (1388165342039833355230882157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP83
  · exact FacP3.primeP82223
  · exact FacP27.primeP1388165342039833355230882157

private theorem hprime_2207 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (417554303, 1), (8686460062143753223765471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP11.primeP417554303
  · exact FacP26.primeP8686460062143753223765471

private theorem hprime_2208 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (31, 1), (37, 1), (181, 1), (1123, 1), (12415993, 1), (7106912047407214027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP37
  · exact FacP0.primeP181
  · exact FacP0.primeP1123
  · exact FacP8.primeP12415993
  · exact FacP22.primeP7106912047407214027

private theorem hprime_2209 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (4013567, 1), (1452802661, 1), (629107782684312259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP7.primeP4013567
  · exact FacP11.primeP1452802661
  · exact FacP21.primeP629107782684312259

private theorem hprime_2210 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (612927554883852872722975259809632589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP612927554883852872722975259809632589

private theorem hprime_2211 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (41, 1), (157, 1), (2003, 1), (13571655639381386681660131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP157
  · exact FacP0.primeP2003
  · exact FacP26.primeP13571655639381386681660131

private theorem hprime_2212 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (595927, 1), (1028409445591344901342326368101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP595927
  · exact FacP28.primeP1028409445591344901342326368101

private theorem hprime_2213 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (12022267, 1), (263537251259765073752826432343, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP12022267
  · exact FacP28.primeP263537251259765073752826432343

private theorem hprime_2214 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (612715769479541922527768029710309343, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP612715769479541922527768029710309343

private theorem hprime_2215 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (523, 1), (3011, 1), (352036621, 1), (4684574045821053611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP523
  · exact FacP0.primeP3011
  · exact FacP10.primeP352036621
  · exact FacP22.primeP4684574045821053611

private theorem hprime_2216 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (13616183773, 1), (44988714147318016218827623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP13.primeP13616183773
  · exact FacP26.primeP44988714147318016218827623

private theorem hprime_2217 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (83, 1), (55229, 1), (171805433, 1), (129360140347506390551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP83
  · exact FacP2.primeP55229
  · exact FacP10.primeP171805433
  · exact FacP23.primeP129360140347506390551

private theorem hprime_2218 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (43, 1), (354816541, 1), (8029712338593428118563287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP10.primeP354816541
  · exact FacP26.primeP8029712338593428118563287

private theorem hprime_2219 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (152362024702731226890699029980836997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP152362024702731226890699029980836997

private theorem hprime_2220 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (35491, 1), (38520169, 1), (14143029847, 1), (45158057969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP35491
  · exact FacP9.primeP38520169
  · exact FacP13.primeP14143029847
  · exact FacP14.primeP45158057969

private theorem hprime_2221 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (353, 1), (1061, 1), (54899058139, 1), (331196764653609164599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP353
  · exact FacP0.primeP1061
  · exact FacP14.primeP54899058139
  · exact FacP23.primeP331196764653609164599

private theorem hprime_2222 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (30853860529845903024074146594807801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP30853860529845903024074146594807801

private theorem hprime_2223 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (101, 2), (60020467320578228700867000724877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP29.primeP60020467320578228700867000724877

private theorem hprime_2224 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (1439, 1), (74311, 1), (361503356231, 1), (428036490091963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP1439
  · exact FacP3.primeP74311
  · exact FacP15.primeP361503356231
  · exact FacP18.primeP428036490091963

private theorem hprime_2225 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (97, 1), (9521, 1), (49663, 1), (20351682396516582127001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP1.primeP9521
  · exact FacP2.primeP49663
  · exact FacP24.primeP20351682396516582127001

private theorem hprime_2226 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (367219, 1), (68468229941, 1), (270803671402635611309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP367219
  · exact FacP14.primeP68468229941
  · exact FacP23.primeP270803671402635611309

private theorem hprime_2227 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (251, 1), (1259, 1), (3187, 1), (1446871, 1), (259982249, 1), (6048616771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP251
  · exact FacP0.primeP1259
  · exact FacP0.primeP3187
  · exact FacP6.primeP1446871
  · exact FacP10.primeP259982249
  · exact FacP12.primeP6048616771

private theorem hprime_2228 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (5099, 1), (113875683048838049401249025779771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP5099
  · exact FacP29.primeP113875683048838049401249025779771

private theorem hprime_2229 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (360944352799, 1), (1695971089631405726206993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP15.primeP360944352799
  · exact FacP25.primeP1695971089631405726206993

private theorem hprime_2230 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4297, 1), (143263, 1), (1406241971, 1), (7864755898568104117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4297
  · exact FacP3.primeP143263
  · exact FacP11.primeP1406241971
  · exact FacP22.primeP7864755898568104117

private theorem hprime_2231 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (23, 1), (53, 1), (29599167375929, 1), (3121355689227208157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP17.primeP29599167375929
  · exact FacP21.primeP3121355689227208157

private theorem hprime_2232 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (11657, 1), (169299737, 1), (9414773917, 1), (103213936691387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP11657
  · exact FacP10.primeP169299737
  · exact FacP13.primeP9414773917
  · exact FacP17.primeP103213936691387

private theorem hprime_2233 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (12547, 1), (3925903, 1), (21608347, 1), (320448263, 1), (19955623007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP12547
  · exact FacP7.primeP3925903
  · exact FacP8.primeP21608347
  · exact FacP10.primeP320448263
  · exact FacP13.primeP19955623007

private theorem hprime_2234 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (286987, 1), (11319921496553232193577863388111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP286987
  · exact FacP29.primeP11319921496553232193577863388111

private theorem hprime_2235 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (71, 1), (2843, 1), (3031260342018809673167742310003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP0.primeP2843
  · exact FacP29.primeP3031260342018809673167742310003

private theorem hprime_2236 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (40813, 1), (7604340349, 1), (21930072017842153852229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP40813
  · exact FacP12.primeP7604340349
  · exact FacP24.primeP21930072017842153852229

private theorem hprime_2237 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (226668511, 1), (44682986783, 1), (12081987027702869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP226668511
  · exact FacP14.primeP44682986783
  · exact FacP19.primeP12081987027702869

private theorem hprime_2238 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2089, 1), (991868988174073077589493745719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2089
  · exact FacP28.primeP991868988174073077589493745719

private theorem hprime_2239 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3001, 1), (48889, 1), (602535931, 1), (12832492677072485951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3001
  · exact FacP2.primeP48889
  · exact FacP11.primeP602535931
  · exact FacP22.primeP12832492677072485951

private theorem hprime_2240 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (35089, 1), (81871128598867, 1), (64932418127679499, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP35089
  · exact FacP17.primeP81871128598867
  · exact FacP20.primeP64932418127679499

private theorem hprime_2241 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (38603, 1), (55547, 1), (25713551, 1), (3335109357798202507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP2.primeP38603
  · exact FacP2.primeP55547
  · exact FacP8.primeP25713551
  · exact FacP21.primeP3335109357798202507

private theorem hprime_2242 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (167, 1), (331, 1), (20117, 1), (153487, 1), (87386618312210667683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP167
  · exact FacP0.primeP331
  · exact FacP1.primeP20117
  · exact FacP3.primeP153487
  · exact FacP23.primeP87386618312210667683

private theorem hprime_2243 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (1663, 1), (51711476001792797297064505704881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP1663
  · exact FacP29.primeP51711476001792797297064505704881

private theorem hprime_2244 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (179, 1), (1201, 1), (3988703, 1), (309505363, 1), (63607211419657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP179
  · exact FacP0.primeP1201
  · exact FacP7.primeP3988703
  · exact FacP10.primeP309505363
  · exact FacP17.primeP63607211419657

private theorem hprime_2245 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (79, 1), (35543, 1), (118751, 1), (141057500400175879899217, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP2.primeP35543
  · exact FacP3.primeP118751
  · exact FacP25.primeP141057500400175879899217

private theorem hprime_2246 : ∀ q e, (q, e) ∈ [(13, 1), (31, 1), (1627, 1), (9788349306291757438597662839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP1627
  · exact FacP27.primeP9788349306291757438597662839

private theorem hprime_2247 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (11231893, 1), (147154831, 1), (73979332958338342727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP11231893
  · exact FacP10.primeP147154831
  · exact FacP22.primeP73979332958338342727

private theorem hprime_2248 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (89, 1), (131, 1), (3671, 1), (620894043384970183267624301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP0.primeP131
  · exact FacP0.primeP3671
  · exact FacP27.primeP620894043384970183267624301

private theorem hprime_2249 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (151, 1), (521, 1), (4557803, 1), (5825359963409709789959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP151
  · exact FacP0.primeP521
  · exact FacP7.primeP4557803
  · exact FacP24.primeP5825359963409709789959

private theorem hprime_2250 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (1183480553812547143170829652455099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP1183480553812547143170829652455099

private theorem hprime_2251 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (53, 1), (239, 1), (10733, 1), (270601, 1), (20050451, 1), (1126592485832971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP53
  · exact FacP0.primeP239
  · exact FacP1.primeP10733
  · exact FacP4.primeP270601
  · exact FacP8.primeP20050451
  · exact FacP18.primeP1126592485832971

private theorem hprime_2252 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1839776681396509, 1), (332143463424006100007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP19.primeP1839776681396509
  · exact FacP23.primeP332143463424006100007

private theorem hprime_2253 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (135145039736603981652106141581998977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP135145039736603981652106141581998977

private theorem hprime_2254 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (9698704091, 1), (4911530544177395099725459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP9698704091
  · exact FacP26.primeP4911530544177395099725459

private theorem hprime_2255 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (383, 1), (572671784600286845379523301971657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP383
  · exact FacP30.primeP572671784600286845379523301971657

private theorem hprime_2256 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (132952676960109817, 1), (24417018697505403887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP20.primeP132952676960109817
  · exact FacP22.primeP24417018697505403887

private theorem hprime_2257 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1093, 1), (534407, 1), (11958334753, 1), (87463651657999933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1093
  · exact FacP5.primeP534407
  · exact FacP13.primeP11958334753
  · exact FacP20.primeP87463651657999933

private theorem hprime_2258 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (199, 1), (408268766153075894619140697887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP199
  · exact FacP28.primeP408268766153075894619140697887

private theorem hprime_2259 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (26347, 1), (23185119167602142000610423231671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP26347
  · exact FacP29.primeP23185119167602142000610423231671

private theorem hprime_2260 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (706141, 1), (485237227, 1), (1555796167, 1), (57703666591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP5.primeP706141
  · exact FacP11.primeP485237227
  · exact FacP11.primeP1555796167
  · exact FacP14.primeP57703666591

private theorem hprime_2261 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (937, 1), (13709, 1), (9509879654846933165225458187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP937
  · exact FacP1.primeP13709
  · exact FacP27.primeP9509879654846933165225458187

private theorem hprime_2262 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (9719609, 1), (62054791, 1), (4971251983, 1), (90239349737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP9719609
  · exact FacP9.primeP62054791
  · exact FacP12.primeP4971251983
  · exact FacP14.primeP90239349737

private theorem hprime_2263 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (31063, 1), (1099898223078381605865525111203, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP2.primeP31063
  · exact FacP28.primeP1099898223078381605865525111203

private theorem hprime_2264 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (1287471573709, 1), (7080183800247470419489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP15.primeP1287471573709
  · exact FacP24.primeP7080183800247470419489

private theorem hprime_2265 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6797444902343365752516976917344334391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP6797444902343365752516976917344334391

private theorem hprime_2266 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (303367766634607, 1), (2013125473733261481479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP18.primeP303367766634607
  · exact FacP23.primeP2013125473733261481479

private theorem hprime_2267 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (611753, 1), (12614016674687, 1), (125953412784163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP611753
  · exact FacP16.primeP12614016674687
  · exact FacP18.primeP125953412784163

private theorem hprime_2268 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (91009, 1), (8101019, 1), (828195288885207336676073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP91009
  · exact FacP7.primeP8101019
  · exact FacP25.primeP828195288885207336676073

private theorem hprime_2269 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (201610967, 1), (11442278862137, 1), (264675267972491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP201610967
  · exact FacP16.primeP11442278862137
  · exact FacP18.primeP264675267972491

private theorem hprime_2270 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (11456212576544129, 1), (572768172681690783899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP19.primeP11456212576544129
  · exact FacP23.primeP572768172681690783899

private theorem hprime_2271 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (61, 1), (499, 1), (5719022058053, 1), (5023969546803821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP61
  · exact FacP0.primeP499
  · exact FacP16.primeP5719022058053
  · exact FacP19.primeP5023969546803821

private theorem hprime_2272 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (113, 1), (73609, 1), (1310446331, 1), (7712738081, 1), (22792207253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP113
  · exact FacP3.primeP73609
  · exact FacP11.primeP1310446331
  · exact FacP12.primeP7712738081
  · exact FacP13.primeP22792207253

private theorem hprime_2273 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (929641, 1), (848292036821, 1), (40741990409512841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP5.primeP929641
  · exact FacP15.primeP848292036821
  · exact FacP20.primeP40741990409512841

private theorem hprime_2274 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (887567, 1), (2693729, 1), (12524893240151634029341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP5.primeP887567
  · exact FacP6.primeP2693729
  · exact FacP24.primeP12524893240151634029341

private theorem hprime_2275 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (67, 1), (347, 1), (1139147, 1), (4609838822424012197527543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP347
  · exact FacP6.primeP1139147
  · exact FacP26.primeP4609838822424012197527543

private theorem hprime_2276 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (881, 1), (2518635607, 1), (3062384777277621580973261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP881
  · exact FacP12.primeP2518635607
  · exact FacP25.primeP3062384777277621580973261

private theorem hprime_2277 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (37243, 1), (546522339719, 1), (638051804248592743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP2.primeP37243
  · exact FacP15.primeP546522339719
  · exact FacP21.primeP638051804248592743

private theorem hprime_2278 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (19, 1), (23, 2), (31, 1), (1361, 1), (58950980483, 1), (858157361066101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP1361
  · exact FacP14.primeP58950980483
  · exact FacP18.primeP858157361066101

private theorem hprime_2279 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (2393, 1), (150636289, 1), (1290802193, 1), (12004704333827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2393
  · exact FacP10.primeP150636289
  · exact FacP11.primeP1290802193
  · exact FacP16.primeP12004704333827

private theorem hprime_2280 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (173, 1), (809, 1), (27138283873, 1), (2723184671840236727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP173
  · exact FacP0.primeP809
  · exact FacP13.primeP27138283873
  · exact FacP21.primeP2723184671840236727

private theorem hprime_2281 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (152388433, 1), (2918644987, 1), (1305105629954787307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP152388433
  · exact FacP12.primeP2918644987
  · exact FacP21.primeP1305105629954787307

private theorem hprime_2282 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2874481, 1), (2363180240235190153852285392943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP2874481
  · exact FacP28.primeP2363180240235190153852285392943

private theorem hprime_2283 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7507, 1), (74353, 1), (13693978549, 1), (424403673305394359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP7507
  · exact FacP3.primeP74353
  · exact FacP13.primeP13693978549
  · exact FacP21.primeP424403673305394359

private theorem hprime_2284 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (17996232053, 1), (361434924911, 1), (430511557303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP13.primeP17996232053
  · exact FacP15.primeP361434924911
  · exact FacP15.primeP430511557303

private theorem hprime_2285 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (87346013, 1), (6982253279920069264449147013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP87346013
  · exact FacP27.primeP6982253279920069264449147013

private theorem hprime_2286 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (239, 1), (17321, 1), (71540728279, 1), (2250218572858843, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP239
  · exact FacP1.primeP17321
  · exact FacP14.primeP71540728279
  · exact FacP19.primeP2250218572858843

private theorem hprime_2287 : ∀ q e, (q, e) ∈ [(5, 1), (71, 1), (3664861, 1), (5783495678837075135050669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP71
  · exact FacP7.primeP3664861
  · exact FacP26.primeP5783495678837075135050669

private theorem hprime_2288 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2713, 1), (221807, 1), (5389871393037802246999619387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2713
  · exact FacP4.primeP221807
  · exact FacP27.primeP5389871393037802246999619387

private theorem hprime_2289 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (19423, 1), (1710592306472522117227202044627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP19423
  · exact FacP28.primeP1710592306472522117227202044627

private theorem hprime_2290 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (119813, 1), (1186813, 1), (91244025593882057375849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP3.primeP119813
  · exact FacP6.primeP1186813
  · exact FacP24.primeP91244025593882057375849

private theorem hprime_2291 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (137, 1), (211, 1), (30187602635892538873928182307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP137
  · exact FacP0.primeP211
  · exact FacP28.primeP30187602635892538873928182307

private theorem hprime_2292 : ∀ q e, (q, e) ∈ [(5, 1), (17, 1), (47, 1), (359, 1), (683, 1), (8287, 1), (8889036985062419228789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP17
  · exact FacP0.primeP47
  · exact FacP0.primeP359
  · exact FacP0.primeP683
  · exact FacP0.primeP8287
  · exact FacP24.primeP8889036985062419228789

private theorem hprime_2293 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (97, 1), (24077, 1), (221671, 1), (1177665501412459291310963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP1.primeP24077
  · exact FacP4.primeP221671
  · exact FacP25.primeP1177665501412459291310963

private theorem hprime_2294 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (49510121, 1), (137126393829950217794048277283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP49510121
  · exact FacP28.primeP137126393829950217794048277283

private theorem hprime_2295 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (229, 1), (34583, 1), (3973043603, 1), (450503286435114053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP229
  · exact FacP2.primeP34583
  · exact FacP12.primeP3973043603
  · exact FacP21.primeP450503286435114053

private theorem hprime_2296 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4852453, 1), (1398882761014038947069490170297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP4852453
  · exact FacP28.primeP1398882761014038947069490170297

private theorem hprime_2297 : ∀ q e, (q, e) ∈ [(5, 1), (19, 1), (23, 1), (29, 1), (849864771175487, 1), (64335160038878173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP18.primeP849864771175487
  · exact FacP20.primeP64335160038878173

private theorem hprime_2298 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (42487, 1), (2243429, 1), (105019559, 1), (11596286634262679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP42487
  · exact FacP6.primeP2243429
  · exact FacP9.primeP105019559
  · exact FacP19.primeP11596286634262679

private theorem hprime_2299 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (3278435513690902311712022512281241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP30.primeP3278435513690902311712022512281241

private theorem hprime_2300 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (787, 1), (6060991, 1), (6658188201629, 1), (213695720252023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP787
  · exact FacP7.primeP6060991
  · exact FacP16.primeP6658188201629
  · exact FacP18.primeP213695720252023

private theorem hprime_2301 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (121852357635062005038543797141020289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP121852357635062005038543797141020289

private theorem hprime_2302 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (127, 1), (1242652852177566842120706240521311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP127
  · exact FacP30.primeP1242652852177566842120706240521311

private theorem hprime_2303 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (1288864406099, 1), (1619492433250670738009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP15.primeP1288864406099
  · exact FacP23.primeP1619492433250670738009

private theorem hprime_2304 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (19321842626940781581023486326791157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP19321842626940781581023486326791157

private theorem hprime_2305 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (2311, 1), (1493961403444355858264179433497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP2311
  · exact FacP28.primeP1493961403444355858264179433497

private theorem hprime_2306 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (127873, 1), (4762383470566522891916855763229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP127873
  · exact FacP29.primeP4762383470566522891916855763229

private theorem hprime_2307 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1741, 1), (699761, 1), (1974952789, 1), (2819499109836231503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1741
  · exact FacP5.primeP699761
  · exact FacP12.primeP1974952789
  · exact FacP21.primeP2819499109836231503

private theorem hprime_2308 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1987, 1), (1476814849, 1), (207521247605668098692981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1987
  · exact FacP11.primeP1476814849
  · exact FacP25.primeP207521247605668098692981

private theorem hprime_2309 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (374138827, 1), (127167162991333891286273389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP374138827
  · exact FacP26.primeP127167162991333891286273389

private theorem hprime_2310 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (313, 1), (3671, 1), (33587, 1), (68976507007, 1), (2691119407213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP313
  · exact FacP0.primeP3671
  · exact FacP2.primeP33587
  · exact FacP14.primeP68976507007
  · exact FacP16.primeP2691119407213

private theorem hprime_2311 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (733, 1), (1087, 1), (224764574893, 1), (37872087907934234177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP733
  · exact FacP0.primeP1087
  · exact FacP14.primeP224764574893
  · exact FacP22.primeP37872087907934234177

private theorem hprime_2312 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (349, 1), (653, 1), (9127, 1), (544630343363513425950079151, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP349
  · exact FacP0.primeP653
  · exact FacP0.primeP9127
  · exact FacP27.primeP544630343363513425950079151

private theorem hprime_2313 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (678299, 1), (1469407, 1), (14893785938874617574439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP5.primeP678299
  · exact FacP6.primeP1469407
  · exact FacP24.primeP14893785938874617574439

private theorem hprime_2314 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2141, 1), (2203961, 1), (2257892779, 1), (8964822786327143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2141
  · exact FacP6.primeP2203961
  · exact FacP12.primeP2257892779
  · exact FacP19.primeP8964822786327143

private theorem hprime_2315 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (180667, 1), (11438873, 1), (10154895119761460765387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP4.primeP180667
  · exact FacP8.primeP11438873
  · exact FacP24.primeP10154895119761460765387

private theorem hprime_2316 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (46215428669, 1), (13166333494623566445197267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP14.primeP46215428669
  · exact FacP26.primeP13166333494623566445197267

private theorem hprime_2317 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (37, 1), (2843, 1), (432037, 1), (10184721257162862226097899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP2843
  · exact FacP5.primeP432037
  · exact FacP26.primeP10184721257162862226097899

private theorem hprime_2318 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (23, 1), (41, 1), (827, 1), (4231589462533, 1), (64001312046019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP827
  · exact FacP16.primeP4231589462533
  · exact FacP17.primeP64001312046019

private theorem hprime_2319 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (47, 1), (23321321, 1), (64242677911, 1), (3319822395154403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP47
  · exact FacP8.primeP23321321
  · exact FacP14.primeP64242677911
  · exact FacP19.primeP3319822395154403

private theorem hprime_2320 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (577, 1), (686201, 1), (307282278727307399368629401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP577
  · exact FacP5.primeP686201
  · exact FacP27.primeP307282278727307399368629401

private theorem hprime_2321 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4451, 1), (6257, 1), (730745702909, 1), (159179232277921949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4451
  · exact FacP0.primeP6257
  · exact FacP15.primeP730745702909
  · exact FacP20.primeP159179232277921949

private theorem hprime_2322 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (743, 1), (9122759707708957126177540260832799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP743
  · exact FacP30.primeP9122759707708957126177540260832799

private theorem hprime_2323 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2124589, 1), (33318310243487676337586180089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP2124589
  · exact FacP28.primeP33318310243487676337586180089

private theorem hprime_2324 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (16158535271, 1), (57671739615221287469647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP13.primeP16158535271
  · exact FacP24.primeP57671739615221287469647

private theorem hprime_2325 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (107, 1), (131, 1), (4127171, 1), (36068257305650805298429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP107
  · exact FacP0.primeP131
  · exact FacP7.primeP4127171
  · exact FacP24.primeP36068257305650805298429

private theorem hprime_2326 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (89, 1), (2897, 1), (7980617, 1), (9689969167, 1), (1794063193961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP0.primeP2897
  · exact FacP7.primeP7980617
  · exact FacP13.primeP9689969167
  · exact FacP15.primeP1794063193961

private theorem hprime_2327 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (233, 1), (11555248147, 1), (420642082248033573120631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP233
  · exact FacP13.primeP11555248147
  · exact FacP25.primeP420642082248033573120631

private theorem hprime_2328 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (30111086291662903193369402423076079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP30.primeP30111086291662903193369402423076079

private theorem hprime_2329 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (31333, 1), (4601703344419393248287506580371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP2.primeP31333
  · exact FacP29.primeP4601703344419393248287506580371

private theorem hprime_2330 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (101, 1), (1519691, 1), (309774599251815055118154637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP101
  · exact FacP6.primeP1519691
  · exact FacP27.primeP309774599251815055118154637

private theorem hprime_2331 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (89, 1), (16932389, 1), (289598527, 1), (1329544814005878671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP8.primeP16932389
  · exact FacP10.primeP289598527
  · exact FacP21.primeP1329544814005878671

private theorem hprime_2332 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (293, 1), (2273, 1), (28933, 1), (2376247, 1), (3625154404155958837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP293
  · exact FacP0.primeP2273
  · exact FacP2.primeP28933
  · exact FacP6.primeP2376247
  · exact FacP21.primeP3625154404155958837

private theorem hprime_2333 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (331, 1), (7331, 1), (690397141969, 1), (1245276403208501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP331
  · exact FacP0.primeP7331
  · exact FacP15.primeP690397141969
  · exact FacP19.primeP1245276403208501

private theorem hprime_2334 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (1424132710894609, 1), (454721052867032967131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP19.primeP1424132710894609
  · exact FacP23.primeP454721052867032967131

private theorem hprime_2335 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (7440893, 1), (70025597039874708794376189161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP7.primeP7440893
  · exact FacP28.primeP70025597039874708794376189161

private theorem hprime_2336 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47541722307271829744632167678902261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP47541722307271829744632167678902261

private theorem hprime_2337 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (24877935158052491, 1), (24422187787474292447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP20.primeP24877935158052491
  · exact FacP22.primeP24422187787474292447

private theorem hprime_2338 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (510000473, 1), (13278775419504489071238842881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP510000473
  · exact FacP27.primeP13278775419504489071238842881

private theorem hprime_2339 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (12413, 1), (2293141, 1), (1632094241, 1), (56171759900953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP12413
  · exact FacP6.primeP2293141
  · exact FacP11.primeP1632094241
  · exact FacP17.primeP56171759900953

private theorem hprime_2340 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (293, 1), (2542201, 1), (53770907261, 1), (798091945181051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP293
  · exact FacP6.primeP2542201
  · exact FacP14.primeP53770907261
  · exact FacP18.primeP798091945181051

private theorem hprime_2341 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (667088771, 1), (4852621632194186233299862079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP667088771
  · exact FacP27.primeP4852621632194186233299862079

private theorem hprime_2342 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (1693, 1), (572293949921, 1), (46745704817255831921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1693
  · exact FacP15.primeP572293949921
  · exact FacP22.primeP46745704817255831921

private theorem hprime_2343 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (91992777937, 1), (20789394008667627075397963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP14.primeP91992777937
  · exact FacP26.primeP20789394008667627075397963

private theorem hprime_2344 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (1283, 1), (7064744103759256857621103761989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP1283
  · exact FacP29.primeP7064744103759256857621103761989

private theorem hprime_2345 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (151, 1), (138610554186919, 1), (2234530311047579143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP151
  · exact FacP18.primeP138610554186919
  · exact FacP21.primeP2234530311047579143

private theorem hprime_2346 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3593797408800691, 1), (13225929268378230739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP19.primeP3593797408800691
  · exact FacP22.primeP13225929268378230739

private theorem hprime_2347 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (293, 1), (2551, 1), (4507, 1), (172229546717715594348395249, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP293
  · exact FacP0.primeP2551
  · exact FacP0.primeP4507
  · exact FacP26.primeP172229546717715594348395249

private theorem hprime_2348 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (15241, 1), (1755867216182179, 1), (120953869911288653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP15241
  · exact FacP19.primeP1755867216182179
  · exact FacP20.primeP120953869911288653

private theorem hprime_2349 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (21822139, 1), (228628643741433155960174041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP8.primeP21822139
  · exact FacP26.primeP228628643741433155960174041

private theorem hprime_2350 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7151, 1), (255234533, 1), (1254761405780146448707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP7151
  · exact FacP10.primeP255234533
  · exact FacP23.primeP1254761405780146448707

private theorem hprime_2351 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4723, 1), (801833, 1), (6543533, 1), (45682814319541725017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4723
  · exact FacP5.primeP801833
  · exact FacP7.primeP6543533
  · exact FacP22.primeP45682814319541725017

private theorem hprime_2352 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (28672057190449, 1), (4235147273331020108213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP17.primeP28672057190449
  · exact FacP24.primeP4235147273331020108213

private theorem hprime_2353 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (8861, 1), (84629, 1), (2075539, 1), (14798111, 1), (8088328043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP8861
  · exact FacP3.primeP84629
  · exact FacP6.primeP2075539
  · exact FacP8.primeP14798111
  · exact FacP13.primeP8088328043

private theorem hprime_2354 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (12916631029351864704370176203256689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP30.primeP12916631029351864704370176203256689

private theorem hprime_2355 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (253367, 1), (646253, 1), (585714601, 1), (1538956319695811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP253367
  · exact FacP5.primeP646253
  · exact FacP11.primeP585714601
  · exact FacP19.primeP1538956319695811

private theorem hprime_2356 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5229061, 1), (1254366417698657131506857795153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP5229061
  · exact FacP28.primeP1254366417698657131506857795153

private theorem hprime_2357 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2239, 1), (271076882102683741638561987493621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2239
  · exact FacP29.primeP271076882102683741638561987493621

private theorem hprime_2358 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (149, 1), (141199547490139, 1), (10377232736475211379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP149
  · exact FacP18.primeP141199547490139
  · exact FacP22.primeP10377232736475211379

private theorem hprime_2359 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (12511, 1), (596693, 1), (1421401, 1), (2750903, 1), (1020615041639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP1.primeP12511
  · exact FacP5.primeP596693
  · exact FacP6.primeP1421401
  · exact FacP6.primeP2750903
  · exact FacP15.primeP1020615041639

private theorem hprime_2360 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (59, 1), (311, 1), (16008541, 1), (82630782467107502669191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP311
  · exact FacP8.primeP16008541
  · exact FacP24.primeP82630782467107502669191

private theorem hprime_2361 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (113, 1), (13831, 1), (1572731, 1), (2752985046565057163308609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP113
  · exact FacP1.primeP13831
  · exact FacP6.primeP1572731
  · exact FacP25.primeP2752985046565057163308609

private theorem hprime_2362 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (421, 1), (57241, 1), (25177142660551414649729529793, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP421
  · exact FacP2.primeP57241
  · exact FacP28.primeP25177142660551414649729529793

private theorem hprime_2363 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (540367, 1), (12522104898496668690538529149709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP540367
  · exact FacP29.primeP12522104898496668690538529149709

private theorem hprime_2364 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (19051, 1), (1579738493826727226605059729307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP1.primeP19051
  · exact FacP28.primeP1579738493826727226605059729307

private theorem hprime_2365 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1129, 1), (1249, 1), (35831, 1), (12006416287165456144962667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1129
  · exact FacP0.primeP1249
  · exact FacP2.primeP35831
  · exact FacP26.primeP12006416287165456144962667

private theorem hprime_2366 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (211, 1), (3907, 1), (448297208432990837858995708811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP211
  · exact FacP0.primeP3907
  · exact FacP28.primeP448297208432990837858995708811

private theorem hprime_2367 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (37, 1), (59, 1), (23269, 1), (1175670427, 1), (30547806698191093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP59
  · exact FacP1.primeP23269
  · exact FacP11.primeP1175670427
  · exact FacP20.primeP30547806698191093

private theorem hprime_2368 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (491, 1), (3202644339893, 1), (138761580198480672383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP491
  · exact FacP16.primeP3202644339893
  · exact FacP23.primeP138761580198480672383

private theorem hprime_2369 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3433, 1), (942257876490268528399543518315127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3433
  · exact FacP30.primeP942257876490268528399543518315127

private theorem hprime_2370 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (599, 1), (5286744293836251798074677225447631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP599
  · exact FacP30.primeP5286744293836251798074677225447631

private theorem hprime_2371 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (198977, 1), (132494189693462078923202977739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP198977
  · exact FacP28.primeP132494189693462078923202977739

private theorem hprime_2372 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (571, 1), (3709, 1), (1023101, 1), (213254850276501905363293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP571
  · exact FacP0.primeP3709
  · exact FacP6.primeP1023101
  · exact FacP25.primeP213254850276501905363293

private theorem hprime_2373 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2267, 1), (44789, 1), (81559, 1), (65571959, 1), (1116514362740869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2267
  · exact FacP2.primeP44789
  · exact FacP3.primeP81559
  · exact FacP9.primeP65571959
  · exact FacP18.primeP1116514362740869

private theorem hprime_2374 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5351, 1), (1263902765274507216241912682508847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP5351
  · exact FacP30.primeP1263902765274507216241912682508847

private theorem hprime_2375 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (5381, 1), (22019330479892219167918691364341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP5381
  · exact FacP29.primeP22019330479892219167918691364341

private theorem hprime_2376 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3049, 1), (1208914787220337, 1), (12673677647715907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3049
  · exact FacP19.primeP1208914787220337
  · exact FacP19.primeP12673677647715907

private theorem hprime_2377 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (89, 1), (653, 1), (2887, 1), (1631911, 1), (33034790750110142311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP89
  · exact FacP0.primeP653
  · exact FacP0.primeP2887
  · exact FacP6.primeP1631911
  · exact FacP22.primeP33034790750110142311

private theorem hprime_2378 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (317, 1), (1357385261, 1), (15712350760195544569962389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP317
  · exact FacP11.primeP1357385261
  · exact FacP26.primeP15712350760195544569962389

private theorem hprime_2379 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (605934559642259922768589005181787297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP605934559642259922768589005181787297

private theorem hprime_2380 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (53, 1), (547, 1), (35279, 1), (42417181057, 1), (2793084915659371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP547
  · exact FacP2.primeP35279
  · exact FacP13.primeP42417181057
  · exact FacP19.primeP2793084915659371

private theorem hprime_2381 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 2), (6226201, 1), (24829433254753, 1), (151301499670823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP7.primeP6226201
  · exact FacP17.primeP24829433254753
  · exact FacP18.primeP151301499670823

private theorem hprime_2382 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (20445287, 1), (8808836688749, 1), (146252149812023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP20445287
  · exact FacP16.primeP8808836688749
  · exact FacP18.primeP146252149812023

private theorem hprime_2383 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (23, 1), (97, 1), (442679687, 1), (142195391762273825647621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP11.primeP442679687
  · exact FacP25.primeP142195391762273825647621

private theorem hprime_2384 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (41, 1), (563, 1), (23221063, 1), (226020167599628895750161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP563
  · exact FacP8.primeP23221063
  · exact FacP25.primeP226020167599628895750161

private theorem hprime_2385 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1109, 1), (11359459, 1), (536499449070042602394035119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1109
  · exact FacP8.primeP11359459
  · exact FacP27.primeP536499449070042602394035119

private theorem hprime_2386 : ∀ q e, (q, e) ∈ [(7, 1), (17, 2), (23, 1), (41, 1), (1335586937723973993139527587707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP28.primeP1335586937723973993139527587707

private theorem hprime_2387 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (11704387, 1), (9277376009471, 1), (5577857195795459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP11704387
  · exact FacP16.primeP9277376009471
  · exact FacP19.primeP5577857195795459

private theorem hprime_2388 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (6043, 1), (10922963008747, 1), (311105903060137517, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP6043
  · exact FacP16.primeP10922963008747
  · exact FacP21.primeP311105903060137517

private theorem hprime_2389 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (1277, 1), (18637, 1), (480099606927825861631833371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP1277
  · exact FacP1.primeP18637
  · exact FacP27.primeP480099606927825861631833371

private theorem hprime_2390 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (38481160477, 1), (864838295655355730213303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP38481160477
  · exact FacP25.primeP864838295655355730213303

private theorem hprime_2391 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (1237, 1), (31513, 1), (180172178353, 1), (2895007133779693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1237
  · exact FacP2.primeP31513
  · exact FacP14.primeP180172178353
  · exact FacP19.primeP2895007133779693

private theorem hprime_2392 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1831, 1), (330713730239670843770933024587909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1831
  · exact FacP29.primeP330713730239670843770933024587909

private theorem hprime_2393 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (1026639726667241, 1), (162333410796210094513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP18.primeP1026639726667241
  · exact FacP23.primeP162333410796210094513

private theorem hprime_2394 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (912672991, 1), (389579588699565301915119973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP11.primeP912672991
  · exact FacP27.primeP389579588699565301915119973

private theorem hprime_2395 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (199, 1), (1004350226813, 1), (3028548485821384472197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP199
  · exact FacP15.primeP1004350226813
  · exact FacP24.primeP3028548485821384472197

private theorem hprime_2396 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (190095792873826405000080515705767031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP30.primeP190095792873826405000080515705767031

private theorem hprime_2397 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (65357, 1), (9258265900696072056175386279949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP65357
  · exact FacP29.primeP9258265900696072056175386279949

private theorem hprime_2398 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (73523, 1), (237049714667, 1), (37081182684209160709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP73523
  · exact FacP14.primeP237049714667
  · exact FacP22.primeP37081182684209160709

private theorem hprime_2399 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (679342541, 1), (993379603379, 1), (35656841756177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP11.primeP679342541
  · exact FacP15.primeP993379603379
  · exact FacP17.primeP35656841756177

def facTablePart_05 : List BandCFacEntry := [
  { C := 125067215, D := 65691648, P := 124115928119, Q := 118149259200, lo := 2758797, hi := 5517591, k := 5626670804615, N0 := 240958446185577437145113788006125867385, pe := [(5, 1), (7, 1), (709, 1), (8419, 1), (356929, 1), (3231361376714429021925629, 1)], hprime := hprime_2000, heq := rfl },
  { C := 125067215, D := 65691648, P := 178915849487, Q := 170314764480, lo := 2762483, hi := 5524963, k := 8100147857375, N0 := 500708247431856175991504847752000469025, pe := [(5, 2), (7, 1), (23, 1), (47, 1), (14593, 1), (131581, 1), (236527, 1), (381666413, 1), (15269280401, 1)], hprime := hprime_2001, heq := rfl },
  { C := 125067215, D := 65691648, P := 24634651109, Q := 23450380800, lo := 2762575, hi := 5525147, k := 1115259825365, N0 := 9492485603945956460740692483144782635, pe := [(5, 1), (7, 1), (211, 1), (1285373812314956866721827011935651, 1)], hprime := hprime_2002, heq := rfl },
  { C := 125067215, D := 65691648, P := 10356374459, Q := 9858508800, lo := 2763453, hi := 5526903, k := 468704743115, N0 := 1677654805800528532611088820216344885, pe := [(5, 1), (7, 1), (401, 1), (119533651998612649277598063428311, 1)], hprime := hprime_2003, heq := rfl },
  { C := 125067215, D := 65691648, P := 173000120617, Q := 164683370880, lo := 27655168, hi := 55310333, k := 782372548825, N0 := 468144349363936067459265518881494945575, pe := [(5, 2), (7, 1), (23, 1), (116309155121474799368761619597886943, 1)], hprime := hprime_2004, heq := rfl },
  { C := 125067215, D := 65691648, P := 124105656881, Q := 118139481600, lo := 2767512, hi := 5535022, k := 5608487097185, N0 := 240918566433704629943590985474066246815, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (593, 1), (10737961403533922365199874286573, 1)], hprime := hprime_2005, heq := rfl },
  { C := 125067215, D := 65691648, P := 178891981993, Q := 170292044160, lo := 2772219, hi := 5544434, k := 8070623691865, N0 := 500574666075674283042047938784346471335, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (4591, 1), (653601561079, 1), (5600810622351982679, 1)], hprime := hprime_2006, heq := rfl },
  { C := 125067215, D := 65691648, P := 49980233731, Q := 47577499200, lo := 277224211, hi := 554448419, k := 22548134035, N0 := 39073608902938352742135493784629593965, pe := [(5, 1), (7, 1), (113, 1), (557, 1), (4513, 1), (3265284361, 1), (1203636919239733123, 1)], hprime := hprime_2007, heq := rfl },
  { C := 125067215, D := 65691648, P := 8894005319, Q := 8466440640, lo := 2772354, hi := 5544706, k := 401229032855, N0 := 1237319577125793921704383823618429545, pe := [(5, 1), (7, 1), (17, 1), (37, 1), (85223, 1), (10155599, 1), (53080633, 1), (1223389472983, 1)], hprime := hprime_2008, heq := rfl },
  { C := 125067215, D := 65691648, P := 124098809389, Q := 118132963200, lo := 2773354, hi := 5546705, k := 5596364625565, N0 := 240891981766020547325358723567337646435, pe := [(5, 1), (7, 1), (990973, 1), (1976610557955703, 1), (3513754116918739, 1)], hprime := hprime_2009, heq := rfl },
  { C := 125067215, D := 65691648, P := 65693930303, Q := 62535802560, lo := 2782369, hi := 5564734, k := 2952937721615, N0 := 67505258555956952207168359230009913585, pe := [(5, 1), (7, 2), (205775466459571, 1), (1338991825973912197823, 1)], hprime := hprime_2010, heq := rfl },
  { C := 125067215, D := 65691648, P := 178864704857, Q := 170266078080, lo := 2783433, hi := 5566863, k := 8036881788425, N0 := 500422023490383770462075217686122729975, pe := [(5, 2), (7, 1), (23, 1), (838158423711619, 1), (148335266369483161061, 1)], hprime := hprime_2011, heq := rfl },
  { C := 125067215, D := 65691648, P := 50493890833, Q := 48066480000, lo := 2783811, hi := 5567620, k := 2268520739905, N0 := 39880885044578818322644753742896860095, pe := [(5, 1), (7, 1), (17, 1), (101, 1), (524411, 1), (8725275359, 1), (145035899816043949, 1)], hprime := hprime_2012, heq := rfl },
  { C := 125067215, D := 65691648, P := 178854475931, Q := 170256340800, lo := 2787663, hi := 5575323, k := 8024228574635, N0 := 500364788521887817926350834647825697365, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (8728943, 1), (19623673, 1), (279129380358541667699, 1)], hprime := hprime_2013, heq := rfl },
  { C := 125067215, D := 65691648, P := 124078266913, Q := 118113408000, lo := 2791032, hi := 5582062, k := 5559997210705, N0 := 240812236564077685948020048797445349295, pe := [(5, 1), (7, 1), (193, 1), (673, 1), (157271, 1), (254279, 1), (1324582431835692348037, 1)], hprime := hprime_2014, heq := rfl },
  { C := 125067215, D := 65691648, P := 85573088131, Q := 81459302400, lo := 2796053, hi := 5592103, k := 3827678985235, N0 := 114541145832914365986738097478058230765, pe := [(5, 1), (7, 1), (23, 1), (158981, 1), (894994607409935551787200146133, 1)], hprime := hprime_2015, heq := rfl },
  { C := 125067215, D := 65691648, P := 10354680257, Q := 9856896000, lo := 2797947, hi := 5595890, k := 462850741745, N0 := 1677105947240879324293592659883338255, pe := [(5, 1), (7, 2), (19, 1), (137029, 1), (293391737, 1), (1348363957, 1), (6646198561, 1)], hprime := hprime_2016, heq := rfl },
  { C := 125067215, D := 65691648, P := 178820379511, Q := 170223883200, lo := 2801859, hi := 5603714, k := 7982051195335, N0 := 500174028933823693068769568718950532665, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (98377, 1), (5140297, 1), (253480152403, 1), (285135038887, 1)], hprime := hprime_2017, heq := rfl },
  { C := 125067215, D := 65691648, P := 13762420513, Q := 13100814720, lo := 2807972, hi := 5615942, k := 612979135825, N0 := 2962625524047233294837397559252134575, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (40903, 1), (1058538825455328886034382353, 1)], hprime := hprime_2018, heq := rfl },
  { C := 125067215, D := 65691648, P := 124057724437, Q := 118093852800, lo := 2808943, hi := 5617883, k := 5523629795845, N0 := 240732504563798904286718540452993308155, pe := [(5, 1), (7, 1), (29, 1), (16651, 1), (226913, 1), (2152393, 1), (49654337, 1), (587340887519, 1)], hprime := hprime_2019, heq := rfl },
  { C := 125067215, D := 65691648, P := 178799921659, Q := 170204408640, lo := 2810448, hi := 5620894, k := 7956744767755, N0 := 500059590638404824501174663339187238645, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (15151025318539761384674281573676329, 1)], hprime := hprime_2020, heq := rfl },
  { C := 125067215, D := 65691648, P := 124054300691, Q := 118090593600, lo := 2811951, hi := 5623900, k := 5517568560035, N0 := 240719217180580892871116346909169103965, pe := [(5, 1), (7, 1), (19, 2), (2111, 1), (3659, 1), (2466521317779890396383560491, 1)], hprime := hprime_2021, heq := rfl },
  { C := 125067215, D := 65691648, P := 7808631139, Q := 7433244000, lo := 2813001, hi := 5625999, k := 347175216115, N0 := 953755222623296476060957879011023885, pe := [(5, 1), (7, 1), (13, 1), (37589, 1), (36669959, 1), (1520737782152423637097, 1)], hprime := hprime_2022, heq := rfl },
  { C := 125067215, D := 65691648, P := 14803558933, Q := 14091897600, lo := 28161435, hi := 56322867, k := 65743808005, N0 := 3427829780000818403519963476055103995, pe := [(5, 1), (23, 1), (227, 1), (7487, 1), (313517, 1), (33763981, 1), (1656811021088581, 1)], hprime := hprime_2023, heq := rfl },
  { C := 125067215, D := 65691648, P := 178782873449, Q := 170188179840, lo := 2817648, hi := 5635294, k := 7935656078105, N0 := 499964235393869083497787887811945944295, pe := [(5, 1), (7, 1), (23, 1), (359, 1), (7621, 1), (5872687, 1), (38654476261969479467783, 1)], hprime := hprime_2024, heq := rfl },
  { C := 125067215, D := 65691648, P := 124044029453, Q := 118080816000, lo := 2821015, hi := 5642028, k := 5499384852605, N0 := 240679357231204205243649294015269867395, pe := [(5, 1), (7, 1), (75223021, 1), (25022792191, 1), (3653290928436975227, 1)], hprime := hprime_2025, heq := rfl },
  { C := 125067215, D := 65691648, P := 64896736963, Q := 61776912960, lo := 28296110, hi := 56592216, k := 286839948115, N0 := 65876830371034725132006507626389159085, pe := [(5, 1), (7, 1), (1882195153458135003771614503611118831, 1)], hprime := hprime_2026, heq := rfl },
  { C := 125067215, D := 65691648, P := 178752186671, Q := 170158968000, lo := 2830705, hi := 5661407, k := 7897696436735, N0 := 499792618866567983022068625470961483265, pe := [(5, 1), (7, 1), (23, 1), (1151, 1), (539409553525228381501442035789523, 1)], hprime := hprime_2027, heq := rfl },
  { C := 125067215, D := 65691648, P := 178748777029, Q := 170155722240, lo := 2832164, hi := 5664324, k := 7893478698805, N0 := 499773552182015736408129733909903675595, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (25819, 1), (68086099, 1), (1583313089, 1), (4208592222227, 1)], hprime := hprime_2028, heq := rfl },
  { C := 125067215, D := 65691648, P := 121239981479, Q := 115411531200, lo := 28330009, hi := 56660014, k := 535232724215, N0 := 229921029910929847821659223453531947785, pe := [(5, 1), (7, 1), (17, 1), (149, 1), (2593435563825276045588621323710247, 1)], hprime := hprime_2029, heq := rfl },
  { C := 125067215, D := 65691648, P := 85552418719, Q := 81439626240, lo := 2834597, hi := 5669190, k := 3774720089455, N0 := 114485819185632464900579339711069708945, pe := [(5, 1), (7, 1), (38839, 1), (8565343, 1), (9832656175472353585531651, 1)], hprime := hprime_2030, heq := rfl },
  { C := 125067215, D := 65691648, P := 65676600013, Q := 62519304960, lo := 2837324, hi := 5674645, k := 2894979074365, N0 := 67469646534594985839314076333593392835, pe := [(5, 1), (7, 1), (1927704186702713881123259323816954081, 1)], hprime := hprime_2031, heq := rfl },
  { C := 125067215, D := 65691648, P := 85548973817, Q := 81436346880, lo := 2841126, hi := 5682249, k := 3765893606825, N0 := 114476599377166438326928908398587007575, pe := [(5, 2), (7, 1), (19, 1), (127, 1), (4414843, 1), (124213569917, 1), (494352849418643, 1)], hprime := hprime_2032, heq := rfl },
  { C := 125067215, D := 65691648, P := 172983072407, Q := 164667142080, lo := 28418457, hi := 56836910, k := 761283859175, N0 := 468052087355936826056764780440985939225, pe := [(5, 2), (7, 1), (23, 1), (1326137, 1), (1203034387, 1), (72888979226100271891, 1)], hprime := hprime_2033, heq := rfl },
  { C := 125067215, D := 65691648, P := 1197566641, Q := 1139995584, lo := 2842888, hi := 5685774, k := 52684590049, N0 := 22432955291636131820692412606510111, pe := [(7, 1), (13, 1), (151, 1), (1632556239839613697743425704571, 1)], hprime := hprime_2034, heq := rfl },
  { C := 125067215, D := 65691648, P := 178718090251, Q := 170126510400, lo := 2845361, hi := 5690719, k := 7855519057435, N0 := 499601968387376397832948948151847598565, pe := [(5, 1), (7, 1), (23, 1), (1699, 1), (5325484657, 1), (68592359720411612446331, 1)], hprime := hprime_2035, heq := rfl },
  { C := 125067215, D := 65691648, P := 178711270967, Q := 170120018880, lo := 2848311, hi := 5696619, k := 7847083581575, N0 := 499563842655892982381863476232415272825, pe := [(5, 2), (7, 1), (23, 1), (563, 1), (33091, 1), (272779863469, 1), (24422747459454829, 1)], hprime := hprime_2036, heq := rfl },
  { C := 125067215, D := 65691648, P := 85542084013, Q := 81429788160, lo := 2854277, hi := 5708550, k := 3748240641565, N0 := 114458160874018062557378927186777649635, pe := [(5, 1), (7, 1), (47, 2), (257, 1), (6659, 1), (17909048897, 1), (48302359139425739, 1)], hprime := hprime_2037, heq := rfl },
  { C := 125067215, D := 65691648, P := 33800251867, Q := 32175360000, lo := 2857287, hi := 5714571, k := 1479482319595, N0 := 17870100013442361156992324483474480405, pe := [(5, 1), (7, 1), (19, 1), (227, 1), (877, 1), (134983252112386269273707109083, 1)], hprime := hprime_2038, heq := rfl },
  { C := 125067215, D := 65691648, P := 178670355263, Q := 170081069760, lo := 2866145, hi := 5732287, k := 7796470726415, N0 := 499335118817476800782519889526554476785, pe := [(5, 1), (7, 1), (23, 1), (659101, 1), (941118391665599919284974268737, 1)], hprime := hprime_2039, heq := rfl },
  { C := 125067215, D := 65691648, P := 123992673263, Q := 118031928000, lo := 2867250, hi := 5734498, k := 5408466315455, N0 := 240480106990561066041453403641174644545, pe := [(5, 1), (7, 1), (179, 1), (337, 1), (4137555650941, 1), (27528613102298150509, 1)], hprime := hprime_2040, heq := rfl },
  { C := 125067215, D := 65691648, P := 178666945621, Q := 170077824000, lo := 2867642, hi := 5735280, k := 7792252988485, N0 := 499316060861634357342057925054277571515, pe := [(5, 1), (7, 1), (23, 1), (620268398585881189244792453483574623, 1)], hprime := hprime_2041, heq := rfl },
  { C := 125067215, D := 65691648, P := 7670878231, Q := 7302113280, lo := 2876375, hi := 5752746, k := 333536474215, N0 := 920401433894798249620644778071640985, pe := [(5, 1), (7, 1), (641, 1), (2543, 1), (1269669571, 1), (3022850179, 1), (4203369013, 1)], hprime := hprime_2042, heq := rfl },
  { C := 125067215, D := 65691648, P := 178646487769, Q := 170058349440, lo := 2876656, hi := 5753308, k := 7766946560905, N0 := 499201720764200774476078449423299429495, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (411716647499, 1), (88599820941211635291473, 1)], hprime := hprime_2043, heq := rfl },
  { C := 125067215, D := 65691648, P := 65662735781, Q := 62506106880, lo := 2882899, hi := 5765794, k := 2848612156565, N0 := 67441163682582093249967091868029942635, pe := [(5, 1), (7, 1), (37, 1), (181, 1), (5043305271757, 1), (57050762755481600309, 1)], hprime := hprime_2044, heq := rfl },
  { C := 125067215, D := 65691648, P := 123975554533, Q := 118015632000, lo := 2883009, hi := 5766015, k := 5378160136405, N0 := 240413708579324574801884171329587703595, pe := [(5, 1), (7, 1), (17, 2), (44263, 1), (1291058177, 1), (415917010119340103903, 1)], hprime := hprime_2045, heq := rfl },
  { C := 125067215, D := 65691648, P := 178629439559, Q := 170042120640, lo := 2884212, hi := 5768421, k := 7745857871255, N0 := 499106447351319438224037865353379095145, pe := [(5, 1), (7, 1), (23, 1), (511509271193, 1), (1212114900060405084214973, 1)], hprime := hprime_2046, heq := rfl },
  { C := 125067215, D := 65691648, P := 178619210633, Q := 170032383360, lo := 2888766, hi := 5777529, k := 7733204657465, N0 := 499049287667945538059551978455817345735, pe := [(5, 1), (7, 1), (23, 1), (1511, 1), (623411059, 1), (658125310064155997346623, 1)], hprime := hprime_2047, heq := rfl },
  { C := 125067215, D := 65691648, P := 12800486519, Q := 12185124000, lo := 2891252, hi := 5782502, k := 553712329415, N0 := 2562949573702864812005344599475510585, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (187281664136124575228742754802741, 1)], hprime := hprime_2048, heq := rfl },
  { C := 125067215, D := 65691648, P := 178598752781, Q := 170012908800, lo := 2897918, hi := 5795834, k := 7707898229885, N0 := 498934978120996266300741747635572362115, pe := [(5, 1), (7, 1), (23, 1), (3761, 1), (52253, 1), (1174783, 1), (2684576936014128363037, 1)], hprime := hprime_2049, heq := rfl },
  { C := 125067215, D := 65691648, P := 178595343139, Q := 170009663040, lo := 2899450, hi := 5798896, k := 7703680491955, N0 := 498915927802774900637072094365978746445, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (436231, 1), (30228535412671251581010737857, 1)], hprime := hprime_2050, heq := rfl },
  { C := 125067215, D := 65691648, P := 31580405677, Q := 30062229120, lo := 2903532, hi := 5807061, k := 1360300199965, N0 := 15599925233499193969618314280374513635, pe := [(5, 1), (7, 1), (23, 1), (109, 1), (149, 1), (3259, 1), (536609, 1), (76845793, 1), (8878742498069, 1)], hprime := hprime_2051, heq := rfl },
  { C := 125067215, D := 65691648, P := 10349597651, Q := 9852057600, lo := 2906869, hi := 5813735, k := 445288737635, N0 := 1675459910340836013668873000021726365, pe := [(5, 1), (7, 1), (17, 1), (2815899008976194980956089075666767, 1)], hprime := hprime_2052, heq := rfl },
  { C := 125067215, D := 65691648, P := 20080018181, Q := 19114704000, lo := 2911588, hi := 5823173, k := 862537348085, N0 := 6306890788162605839007949068614011915, pe := [(5, 1), (7, 1), (43, 1), (1217, 1), (3443406005270083473607803661099, 1)], hprime := hprime_2053, heq := rfl },
  { C := 125067215, D := 65691648, P := 178568066003, Q := 169983696960, lo := 2911760, hi := 5823517, k := 7669938588515, N0 := 498763538350068680087930258842401174685, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (2111, 1), (624422321, 1), (1680223087, 1), (5278242593237, 1)], hprime := hprime_2054, heq := rfl },
  { C := 125067215, D := 65691648, P := 28803236401, Q := 27418567680, lo := 2919861, hi := 5839718, k := 1233737780065, N0 := 12976861952112956843878007207222015135, pe := [(5, 1), (7, 1), (38167, 1), (352853, 1), (27530861471505579988671911, 1)], hprime := hprime_2055, heq := rfl },
  { C := 125067215, D := 65691648, P := 172427300761, Q := 164138083200, lo := 292238100, hi := 584476198, k := 73792576585, N0 := 465049325624104266803827611429897151415, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (199, 1), (229, 1), (8699, 1), (11605981, 1), (38353537, 1), (19371857599, 1)], hprime := hprime_2056, heq := rfl },
  { C := 125067215, D := 65691648, P := 178544198509, Q := 169960976640, lo := 2922621, hi := 5845239, k := 7640414423005, N0 := 498630216673003431549411930765979023395, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (101, 1), (227, 1), (421, 1), (259810340746719250967265011, 1)], hprime := hprime_2057, heq := rfl },
  { C := 125067215, D := 65691648, P := 178533969583, Q := 169951239360, lo := 2927302, hi := 5854600, k := 7627761209215, N0 := 498573084266847666302041441020857593985, pe := [(5, 1), (7, 1), (23, 3), (199, 1), (74761, 1), (78695354940537296513692067, 1)], hprime := hprime_2058, heq := rfl },
  { C := 125067215, D := 65691648, P := 178523740657, Q := 169941502080, lo := 2931998, hi := 5863992, k := 7615107995425, N0 := 498515955133958077244724798934029002975, pe := [(5, 2), (7, 1), (23, 1), (311, 1), (696937, 1), (8752123417, 1), (65289874541115041, 1)], hprime := hprime_2059, heq := rfl },
  { C := 125067215, D := 65691648, P := 85500745189, Q := 81390435840, lo := 2935859, hi := 5871715, k := 3642322850005, N0 := 114347561041070774517103719484290756395, pe := [(5, 1), (7, 1), (29, 1), (991147, 1), (549904111, 1), (206697786750079865129, 1)], hprime := hprime_2060, heq := rfl },
  { C := 125067215, D := 65691648, P := 178513511731, Q := 169931764800, lo := 2936709, hi := 5873415, k := 7602454781635, N0 := 498458829274334664377462004505493250365, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (572687, 1), (903701, 1), (10268365463, 1), (3149113282969, 1)], hprime := hprime_2061, heq := rfl },
  { C := 125067215, D := 65691648, P := 43188716981, Q := 41112489600, lo := 2938507, hi := 5877011, k := 1838176843685, N0 := 29176131720768992150086919721821620315, pe := [(5, 1), (7, 1), (13, 1), (587, 1), (613, 1), (617, 1), (288823531944079394969939459, 1)], hprime := hprime_2062, heq := rfl },
  { C := 125067215, D := 65691648, P := 12798554443, Q := 12183284736, lo := 2939670, hi := 5879336, k := 544510283611, N0 := 2562175926066598864183130154529747109, pe := [(7, 1), (17, 1), (23, 1), (127, 1), (653, 1), (1809539, 1), (506577121, 1), (12314129813213, 1)], hprime := hprime_2063, heq := rfl },
  { C := 125067215, D := 65691648, P := 178506692447, Q := 169925273280, lo := 2939859, hi := 5879715, k := 7594019305775, N0 := 498420747186400264793761168029965436625, pe := [(5, 3), (7, 1), (23, 1), (43783, 1), (565659007089481554974056742611, 1)], hprime := hprime_2064, heq := rfl },
  { C := 125067215, D := 65691648, P := 65645405491, Q := 62489609280, lo := 2941996, hi := 5883990, k := 2790653509315, N0 := 67405568573911828144453913600537837885, pe := [(5, 1), (7, 3), (11383, 1), (114671, 1), (14117093, 1), (2132927239187104411, 1)], hprime := hprime_2065, heq := rfl },
  { C := 125067215, D := 65691648, P := 123910503359, Q := 117953707200, lo := 2944549, hi := 5889094, k := 5262996656015, N0 := 240161478227165079626423142573345615985, pe := [(5, 1), (7, 1), (31, 1), (163, 1), (33023, 1), (42281, 1), (972577527634373671729889, 1)], hprime := hprime_2066, heq := rfl },
  { C := 125067215, D := 65691648, P := 178496463521, Q := 169915536000, lo := 2944597, hi := 5889191, k := 7581366091985, N0 := 498363626782220478909921453031917748015, pe := [(5, 1), (7, 1), (23, 1), (2087, 1), (296638835966048611433643616372229, 1)], hprime := hprime_2067, heq := rfl },
  { C := 125067215, D := 65691648, P := 178482824953, Q := 169902552960, lo := 2950939, hi := 5901874, k := 7564495140265, N0 := 498287471335061482915996707169643022935, pe := [(5, 1), (7, 1), (23, 1), (563, 1), (863, 1), (1568579, 1), (812191612645446926348317, 1)], hprime := hprime_2068, heq := rfl },
  { C := 125067215, D := 65691648, P := 123903655867, Q := 117947188800, lo := 2951183, hi := 5902364, k := 5250874184395, N0 := 240134935364750582775641907680511159605, pe := [(5, 1), (7, 1), (593, 1), (11569980022392222730698236939557271, 1)], hprime := hprime_2069, heq := rfl },
  { C := 125067215, D := 65691648, P := 10233262447, Q := 9741312000, lo := 29548100, hi := 59096196, k := 43313976895, N0 := 1638004903866438029526040490742983105, pe := [(5, 1), (7, 1), (163, 1), (443, 1), (342642041351, 1), (1891538450331818317, 1)], hprime := hprime_2070, heq := rfl },
  { C := 125067215, D := 65691648, P := 85490410483, Q := 81380597760, lo := 2957001, hi := 5913999, k := 3615843402115, N0 := 114319919436211532840166528157339369085, pe := [(5, 1), (7, 1), (550973, 1), (1880401, 1), (75462571519, 1), (41777406347813, 1)], hprime := hprime_2071, heq := rfl },
  { C := 125067215, D := 65691648, P := 31576833839, Q := 30058828800, lo := 2958485, hi := 5916966, k := 1334882236415, N0 := 15596396537212581064693972808454211585, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (17417, 1), (669241, 1), (7521080259758114584081, 1)], hprime := hprime_2072, heq := rfl },
  { C := 125067215, D := 65691648, P := 178465776743, Q := 169886324160, lo := 2958906, hi := 5917809, k := 7543406450615, N0 := 498192285209278178398725393987531712585, pe := [(5, 1), (7, 1), (23, 1), (66905173, 1), (449458201, 1), (1924805383, 1), (10692155983, 1)], hprime := hprime_2073, heq := rfl },
  { C := 125067215, D := 65691648, P := 178462367101, Q := 169883078400, lo := 2960505, hi := 5921006, k := 7539188712685, N0 := 498173249075210242891955747237207063315, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (738137639, 1), (28910072010397452099809093, 1)], hprime := hprime_2074, heq := rfl },
  { C := 125067215, D := 65691648, P := 178455547817, Q := 169876586880, lo := 2963707, hi := 5927412, k := 7530753236825, N0 := 498135177898163097275101069622655377575, pe := [(5, 2), (7, 1), (13, 1), (23, 2), (701, 1), (1123, 1), (80369, 1), (79960254719, 1), (81818145509, 1)], hprime := hprime_2075, heq := rfl },
  { C := 125067215, D := 65691648, P := 9532334729, Q := 9074083200, lo := 2965700, hi := 5931398, k := 401990417465, N0 := 1421299728470105832680233870171374535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (67, 1), (88729, 1), (1916217109, 1), (16130218557961063, 1)], hprime := hprime_2076, heq := rfl },
  { C := 125067215, D := 65691648, P := 10346773981, Q := 9849369600, lo := 2971177, hi := 5942351, k := 435532068685, N0 := 1674545794604916600386101128613595315, pe := [(5, 1), (7, 2), (47, 1), (2557, 1), (47309, 1), (39649133653, 1), (30319699181389, 1)], hprime := hprime_2077, heq := rfl },
  { C := 125067215, D := 65691648, P := 123883113391, Q := 117927633600, lo := 2971273, hi := 5942543, k := 5214506769535, N0 := 240055315578616478700656313952301294465, pe := [(5, 1), (7, 1), (9907, 1), (692310820858603523340369187594057, 1)], hprime := hprime_2078, heq := rfl },
  { C := 125067215, D := 65691648, P := 7211320547, Q := 6864648000, lo := 2978198, hi := 5956392, k := 302834241395, N0 := 813423481393889512411857260977598605, pe := [(5, 1), (7, 1), (4721856059, 1), (4921935486083031355529917, 1)], hprime := hprime_2079, heq := rfl },
  { C := 125067215, D := 65691648, P := 178424861039, Q := 169847375040, lo := 2978210, hi := 5956417, k := 7492793595455, N0 := 497963875604414911044551182477783402945, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (89, 1), (218711, 1), (538628480483163640102961609, 1)], hprime := hprime_2080, heq := rfl },
  { C := 125067215, D := 65691648, P := 85480075777, Q := 81370759680, lo := 2978455, hi := 5956908, k := 3589363954225, N0 := 114292281172703323296481981069856116175, pe := [(5, 2), (7, 1), (83, 1), (2205661669, 1), (70367237911, 1), (50698062185593, 1)], hprime := hprime_2081, heq := rfl },
  { C := 125067215, D := 65691648, P := 178411222471, Q := 169834392000, lo := 2984703, hi := 5969402, k := 7475922643735, N0 := 497887750707740226157795681426241836265, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (47576469250620184057123333151098121, 1)], hprime := hprime_2082, heq := rfl },
  { C := 125067215, D := 65691648, P := 172952385629, Q := 164637930240, lo := 29904535, hi := 59809067, k := 723324217805, N0 := 467886038654401424862640384856119596595, pe := [(5, 1), (7, 1), (23, 1), (563, 1), (797, 1), (77849, 1), (16638893865123826012522361, 1)], hprime := hprime_2083, heq := rfl },
  { C := 125067215, D := 65691648, P := 65631541259, Q := 62476411200, lo := 2991072, hi := 5982141, k := 2744286591515, N0 := 67377099252052296564979812838113920485, pe := [(5, 1), (7, 1), (1612727, 1), (172319233, 1), (6927071262401496797281, 1)], hprime := hprime_2084, heq := rfl },
  { C := 125067215, D := 65691648, P := 14906888527, Q := 14190264000, lo := 2992353, hi := 5984703, k := 623042801695, N0 := 3475850678110493447689145120399118305, pe := [(5, 1), (19, 1), (23, 1), (41, 1), (38799471765479638864644138197233, 1)], hprime := hprime_2085, heq := rfl },
  { C := 125067215, D := 65691648, P := 178390764619, Q := 169814917440, lo := 2994497, hi := 5988991, k := 7450616216155, N0 := 497773574273615452794508588709905614245, pe := [(5, 1), (7, 1), (23, 1), (29383, 1), (3446789, 1), (35455101257, 1), (172205252273651, 1)], hprime := hprime_2086, heq := rfl },
  { C := 125067215, D := 65691648, P := 123859147169, Q := 117904819200, lo := 2995068, hi := 5990133, k := 5172078118865, N0 := 239962442513563235809831206612654553135, pe := [(5, 1), (7, 1), (17, 1), (19, 1), (29, 1), (113, 1), (20249, 1), (1751194499191, 1), (182666244917549, 1)], hprime := hprime_2087, heq := rfl },
  { C := 125067215, D := 65691648, P := 27992157673, Q := 26646480000, lo := 2999415, hi := 5998828, k := 1167195089305, N0 := 12256313312420676179303207684670510695, pe := [(5, 1), (7, 2), (17, 1), (2942692271889718170300890200401083, 1)], hprime := hprime_2088, heq := rfl },
  { C := 125067215, D := 65691648, P := 50455453907, Q := 48029889600, lo := 3004267, hi := 6008530, k := 2100454762595, N0 := 39820190902515037732486644644420245405, pe := [(5, 1), (7, 1), (53, 1), (281, 1), (110573, 1), (974089, 1), (709259843796992082223, 1)], hprime := hprime_2089, heq := rfl },
  { C := 125067215, D := 65691648, P := 120966081799, Q := 115150795200, lo := 300570853, hi := 601141702, k := 50333859415, N0 := 228883342442975056978052722041419612585, pe := [(5, 1), (7, 1), (18283833517, 1), (357667010242624894177988143, 1)], hprime := hprime_2090, heq := rfl },
  { C := 125067215, D := 65691648, P := 178363487483, Q := 169788951360, lo := 3007660, hi := 6015317, k := 7416874312715, N0 := 497621359395105295714905294961946090485, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (233, 1), (12217184383, 1), (7488211213347889334467, 1)], hprime := hprime_2091, heq := rfl },
  { C := 125067215, D := 65691648, P := 7804501591, Q := 7429312800, lo := 3010484, hi := 6020964, k := 324229549735, N0 := 952746691627171585090622297187922265, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (227, 1), (677, 1), (11251, 1), (4751741, 1), (651824805829217, 1)], hprime := hprime_2092, heq := rfl },
  { C := 125067215, D := 65691648, P := 10345079779, Q := 9847756800, lo := 3011164, hi := 6022324, k := 429678067315, N0 := 1673997444892010355600386632688140685, pe := [(5, 1), (7, 1), (71, 1), (3677, 1), (183203922462379428116196404173, 1)], hprime := hprime_2093, heq := rfl },
  { C := 125067215, D := 65691648, P := 123838604693, Q := 117885264000, lo := 3015777, hi := 6031551, k := 5135710704005, N0 := 239882851331034637786259473472898575995, pe := [(5, 1), (7, 1), (607, 1), (164657090443, 1), (68574402144244368589157, 1)], hprime := hprime_2094, heq := rfl },
  { C := 125067215, D := 65691648, P := 123831757201, Q := 117878745600, lo := 3022745, hi := 6045487, k := 5123588232385, N0 := 239856323870561567270854932743077751615, pe := [(5, 1), (7, 1), (54787, 1), (3731009, 1), (249531539, 1), (134355010400039197, 1)], hprime := hprime_2095, heq := rfl },
  { C := 125067215, D := 65691648, P := 14905612853, Q := 14189049600, lo := 3025507, hi := 6051012, k := 616162567205, N0 := 3475255791060310524189357985635064795, pe := [(5, 1), (23, 1), (311, 1), (97169181911374542826488410055503, 1)], hprime := hprime_2096, heq := rfl },
  { C := 125067215, D := 65691648, P := 178319162137, Q := 169746756480, lo := 3029307, hi := 6058611, k := 7362043719625, N0 := 497374059862063296009699965438953246775, pe := [(5, 2), (7, 1), (23, 1), (119267, 1), (1036088733654622922116757948933, 1)], hprime := hprime_2097, heq := rfl },
  { C := 125067215, D := 65691648, P := 85455961463, Q := 81347804160, lo := 3029768, hi := 6059533, k := 3527578575815, N0 := 114227804885327070434978321019215715385, pe := [(5, 1), (7, 1), (181, 1), (739, 1), (6397, 1), (3814208439095706901505538257, 1)], hprime := hprime_2098, heq := rfl },
  { C := 125067215, D := 65691648, P := 178312342853, Q := 169740264960, lo := 3032666, hi := 6065329, k := 7353608243765, N0 := 497336019235500461500014532635134719435, pe := [(5, 1), (7, 1), (23, 1), (326831, 1), (38911919, 1), (1446045607, 1), (33594342923929, 1)], hprime := hprime_2099, heq := rfl },
  { C := 125067215, D := 65691648, P := 6971407981, Q := 6636268800, lo := 3035069, hi := 6070135, k := 287273521885, N0 := 760200410522332491392085425425870115, pe := [(5, 1), (7, 1), (32781211, 1), (731264802419, 1), (906067164404321, 1)], hprime := hprime_2100, heq := rfl },
  { C := 125067215, D := 65691648, P := 6712837463, Q := 6390128640, lo := 3038105, hi := 6076206, k := 276342121895, N0 := 704854318133409283100297586288482905, pe := [(5, 1), (7, 1), (17, 1), (19, 1), (23, 1), (3217, 1), (842655192136860332016183431, 1)], hprime := hprime_2101, heq := rfl },
  { C := 125067215, D := 65691648, P := 14951274881, Q := 14232516480, lo := 3038287, hi := 6076570, k := 615450591665, N0 := 3496580677829946052407136773745491535, pe := [(5, 1), (7, 1), (13, 1), (7589, 1), (806658639516281, 1), (1255329729756653, 1)], hprime := hprime_2102, heq := rfl },
  { C := 125067215, D := 65691648, P := 50022164923, Q := 47617416000, lo := 30385385, hi := 60770768, k := 205892836555, N0 := 39139199589884467665403551673766683445, pe := [(5, 1), (7, 1), (281, 1), (653, 1), (1171263266317, 1), (5203192234896749767, 1)], hprime := hprime_2103, heq := rfl },
  { C := 125067215, D := 65691648, P := 12794690291, Q := 12179606208, lo := 3041586, hi := 6083168, k := 526106192003, N0 := 2560628981144903249512109818837505917, pe := [(7, 1), (17, 1), (23, 1), (31, 1), (43, 1), (44667503, 1), (15712671626932674798359, 1)], hprime := hprime_2104, heq := rfl },
  { C := 125067215, D := 65691648, P := 178288475359, Q := 169717544640, lo := 3044484, hi := 6088964, k := 7324084078255, N0 := 497202888498962157381303984625794808145, pe := [(5, 1), (7, 1), (23, 1), (3079, 1), (6465677, 1), (19324863199, 1), (1605453163896217, 1)], hprime := hprime_2105, heq := rfl },
  { C := 125067215, D := 65691648, P := 65614210969, Q := 62459913600, lo := 3054799, hi := 6109594, k := 2686327944265, N0 := 67341521056073732721807739199546231735, pe := [(5, 1), (7, 1), (33203, 1), (129919, 1), (1538843993, 1), (289847987462270521, 1)], hprime := hprime_2106, heq := rfl },
  { C := 125067215, D := 65691648, P := 22532442857, Q := 21449232000, lo := 3057946, hi := 6115888, k := 921557038745, N0 := 7941520418925607842819014931130321255, pe := [(5, 1), (7, 2), (41, 1), (137, 1), (167747, 1), (576161, 1), (953832541, 1), (62598279101, 1)], hprime := hprime_2107, heq := rfl },
  { C := 125067215, D := 65691648, P := 178257788581, Q := 169688332800, lo := 3059818, hi := 6119633, k := 7286124436885, N0 := 497031746595256604463392632737271915115, pe := [(5, 1), (7, 1), (23, 1), (173, 1), (3568963821457341072512064285622891, 1)], hprime := hprime_2108, heq := rfl },
  { C := 125067215, D := 65691648, P := 123790672249, Q := 117839635200, lo := 3065257, hi := 6130510, k := 5050853402665, N0 := 239697189911605996849181076690180069335, pe := [(5, 1), (7, 1), (23, 1), (149, 1), (219632885671, 1), (9098785486485747750793, 1)], hprime := hprime_2109, heq := rfl },
  { C := 125067215, D := 65691648, P := 10342820843, Q := 9845606400, lo := 3066205, hi := 6132408, k := 421872732155, N0 := 1673266451624888332934040702860195845, pe := [(5, 1), (7, 2), (1457080428404413, 1), (4687221688718243237, 1)], hprime := hprime_2110, heq := rfl },
  { C := 125067215, D := 65691648, P := 85438736953, Q := 81331407360, lo := 3067534, hi := 6135065, k := 3483446162665, N0 := 114181761532180806454270235114604448535, pe := [(5, 1), (7, 1), (63887777, 1), (51063539803186366464464818013, 1)], hprime := hprime_2111, heq := rfl },
  { C := 125067215, D := 65691648, P := 178240740371, Q := 169672104000, lo := 3068407, hi := 6136810, k := 7265035747235, N0 := 496936680489233093581429067025898012765, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (41, 1), (1823, 1), (5399941, 1), (27167813, 1), (3311631717835351, 1)], hprime := hprime_2112, heq := rfl },
  { C := 125067215, D := 65691648, P := 178237330729, Q := 169668858240, lo := 3070130, hi := 6140258, k := 7260818009305, N0 := 496917668359117116801720969769720845095, pe := [(5, 1), (7, 1), (23, 1), (72493, 1), (944179, 1), (9018579726391729048928957, 1)], hprime := hprime_2113, heq := rfl },
  { C := 125067215, D := 65691648, P := 178227101803, Q := 169659120960, lo := 3075313, hi := 6150624, k := 7248164795515, N0 := 496860634150946637255965909773384567685, pe := [(5, 1), (7, 1), (23, 1), (229, 1), (2210233, 1), (9469301, 1), (128779651676216460481, 1)], hprime := hprime_2114, heq := rfl },
  { C := 125067215, D := 65691648, P := 123780401011, Q := 117829857600, lo := 3076077, hi := 6152150, k := 5032669695235, N0 := 239657414672907154066285841692855808765, pe := [(5, 1), (7, 1), (13, 1), (821101, 1), (27064429439, 1), (23701946658319924697, 1)], hprime := hprime_2115, heq := rfl },
  { C := 125067215, D := 65691648, P := 178216872877, Q := 169649383680, lo := 3080515, hi := 6161026, k := 7235511581725, N0 := 496803603216042333900264697435341128675, pe := [(5, 2), (7, 1), (23, 1), (101, 1), (251, 1), (17903, 1), (39541, 1), (6877811942351324215799, 1)], hprime := hprime_2116, heq := rfl },
  { C := 125067215, D := 65691648, P := 178199824667, Q := 169633154880, lo := 3089224, hi := 6178445, k := 7214422892075, N0 := 496708558931793330951993449445919482325, pe := [(5, 2), (7, 1), (23, 1), (47, 1), (79, 1), (101, 1), (942847702109, 1), (349018050892565389, 1)], hprime := hprime_2117, heq := rfl },
  { C := 125067215, D := 65691648, P := 85428402247, Q := 81321569280, lo := 3090657, hi := 6181311, k := 3456966714775, N0 := 114154139975427757576848909224461867625, pe := [(5, 3), (7, 1), (947, 1), (1205653, 1), (114264494667598252786770293, 1)], hprime := hprime_2118, heq := rfl },
  { C := 125067215, D := 65691648, P := 50441476843, Q := 48016584000, lo := 3093441, hi := 6186880, k := 2039339861755, N0 := 39798131764891640333928561148699818245, pe := [(5, 1), (7, 1), (2393, 1), (8296258474301773, 1), (57275602759301963, 1)], hprime := hprime_2119, heq := rfl },
  { C := 125067215, D := 65691648, P := 23964894461, Q := 22812814080, lo := 30944053, hi := 61888103, k := 96859411565, N0 := 8983343652252682076714387707870751635, pe := [(5, 1), (7, 2), (17, 1), (43, 1), (2521, 1), (3463, 1), (17509, 1), (260539, 1), (3616477, 1), (348264673, 1)], hprime := hprime_2120, heq := rfl },
  { C := 125067215, D := 65691648, P := 178175957173, Q := 169610434560, lo := 3101503, hi := 6203002, k := 7184898726565, N0 := 496575512209086882377998324666095756635, pe := [(5, 1), (7, 1), (23, 1), (5851, 1), (758523211, 1), (138992205385494480496487, 1)], hprime := hprime_2121, heq := rfl },
  { C := 125067215, D := 65691648, P := 18135365713, Q := 17263532160, lo := 31048547, hi := 62097090, k := 73051400065, N0 := 5144457786071672019801215071979051135, pe := [(5, 1), (7, 1), (41, 1), (2203, 1), (1150750169221, 1), (1414139203674610667, 1)], hprime := hprime_2122, heq := rfl },
  { C := 125067215, D := 65691648, P := 65600346737, Q := 62446715520, lo := 3107795, hi := 6215586, k := 2639961026465, N0 := 67313065264367562152206522140261847135, pe := [(5, 1), (7, 1), (31431093504817, 1), (61188785424536410439333, 1)], hprime := hprime_2123, heq := rfl },
  { C := 125067215, D := 65691648, P := 123746163551, Q := 117797265600, lo := 3112715, hi := 6225426, k := 4972057337135, N0 := 239524854380248933166146608858819846865, pe := [(5, 1), (7, 1), (127, 1), (118066664731, 1), (456406188518784278046047, 1)], hprime := hprime_2124, heq := rfl },
  { C := 125067215, D := 65691648, P := 12910595329, Q := 12289939200, lo := 3117496, hi := 6234988, k := 517945564465, N0 := 2607231742844227062784268168644387535, pe := [(5, 1), (7, 1), (17, 2), (653, 1), (131489, 1), (3002003153499961487437177, 1)], hprime := hprime_2125, heq := rfl },
  { C := 125067215, D := 65691648, P := 178138451111, Q := 169574731200, lo := 3121003, hi := 6242003, k := 7138503609335, N0 := 496366474793618972709455452824736838665, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (79, 1), (47951, 1), (316753, 1), (2336473, 1), (3804707, 1), (1344344653, 1)], hprime := hprime_2126, heq := rfl },
  { C := 125067215, D := 65691648, P := 123729044821, Q := 117780969600, lo := 3131371, hi := 6262738, k := 4941751158085, N0 := 239458587985653239086949040801635465915, pe := [(5, 1), (7, 1), (19, 1), (360088102234065021183382016243060851, 1)], hprime := hprime_2127, heq := rfl },
  { C := 125067215, D := 65691648, P := 178117993259, Q := 169555256640, lo := 3131747, hi := 6263490, k := 7113197181755, N0 := 496252472933690262815706901884018664645, pe := [(5, 1), (7, 1), (23, 1), (24504551, 1), (25157069774365979741857965239, 1)], hprime := hprime_2128, heq := rfl },
  { C := 125067215, D := 65691648, P := 178107764333, Q := 169545519360, lo := 3137147, hi := 6274292, k := 7100543967965, N0 := 496195476913625172153913397901098835235, pe := [(5, 1), (7, 1), (23, 1), (258929933599, 1), (2380535491665891156702073, 1)], hprime := hprime_2129, heq := rfl },
  { C := 125067215, D := 65691648, P := 178104354691, Q := 169542273600, lo := 3138952, hi := 6277901, k := 7096326230035, N0 := 496176478967662625531105307164190633965, pe := [(5, 1), (7, 1), (23, 1), (347, 1), (7819617733, 1), (227156566113465283171663, 1)], hprime := hprime_2130, heq := rfl },
  { C := 125067215, D := 65691648, P := 50434488311, Q := 48009931200, lo := 3140063, hi := 6280124, k := 2008782411335, N0 := 39787104487978082561494856090675636665, pe := [(5, 1), (7, 2), (17, 1), (22367, 1), (1166774940173, 1), (366043330449547111, 1)], hprime := hprime_2131, heq := rfl },
  { C := 125067215, D := 65691648, P := 123718773583, Q := 117771192000, lo := 3142674, hi := 6285346, k := 4923567450655, N0 := 239418832549450515878109555442471589345, pe := [(5, 1), (7, 1), (46489, 1), (31892997307, 1), (37908095509, 1), (121706215381, 1)], hprime := hprime_2132, heq := rfl },
  { C := 125067215, D := 65691648, P := 123715349837, Q := 117767932800, lo := 3146461, hi := 6292919, k := 4917506214845, N0 := 239405581470808723681609569568608089155, pe := [(5, 1), (7, 1), (6840159470594534962331701987674516833, 1)], hprime := hprime_2133, heq := rfl },
  { C := 125067215, D := 65691648, P := 65589948563, Q := 62436816960, lo := 3148780, hi := 6297556, k := 2605185838115, N0 := 67291727366882664519551867092547589085, pe := [(5, 1), (7, 1), (122391679, 1), (14750118815389, 1), (1064991695067701, 1)], hprime := hprime_2134, heq := rfl },
  { C := 125067215, D := 65691648, P := 178083896839, Q := 169522799040, lo := 3149824, hi := 6299645, k := 7071019802455, N0 := 496062498929508423571049073945424715945, pe := [(5, 1), (7, 1), (23, 1), (50839, 1), (12121141382496330788525048419091, 1)], hprime := hprime_2135, heq := rfl },
  { C := 125067215, D := 65691648, P := 84208906939, Q := 80160675840, lo := 31684813, hi := 63369623, k := 332391863755, N0 := 110918255904164597607947659493408942645, pe := [(5, 1), (7, 1), (167, 1), (181, 1), (107453, 1), (975711438896061428543727937, 1)], hprime := hprime_2136, heq := rfl },
  { C := 125067215, D := 65691648, P := 172918289209, Q := 164605472640, lo := 31749997, hi := 63499990, k := 681146838505, N0 := 467701574648282838875292781710470287895, pe := [(5, 1), (7, 1), (23, 1), (3767, 1), (13147, 1), (32611, 1), (81551, 1), (2325671, 1), (1896745156981, 1)], hprime := hprime_2137, heq := rfl },
  { C := 125067215, D := 65691648, P := 123687959869, Q := 117741859200, lo := 3177093, hi := 6354182, k := 4869016328365, N0 := 239299586043338465825646849003140343635, pe := [(5, 1), (7, 1), (59, 1), (673, 1), (719, 1), (5897, 1), (3744545608717, 1), (10845452691833, 1)], hprime := hprime_2138, heq := rfl },
  { C := 125067215, D := 65691648, P := 12789860101, Q := 12175008048, lo := 3179466, hi := 6358930, k := 503101077493, N0 := 2558695956900601757998475438345865227, pe := [(7, 1), (17, 1), (23, 1), (934854204201900532699479517115771, 1)], hprime := hprime_2139, heq := rfl },
  { C := 125067215, D := 65691648, P := 123684536123, Q := 117738600000, lo := 3180965, hi := 6361926, k := 4862955092555, N0 := 239286338265112693558156154735636907445, pe := [(5, 1), (7, 1), (17, 1), (1155650059, 1), (4358789789, 1), (79837819560584681, 1)], hprime := hprime_2140, heq := rfl },
  { C := 125067215, D := 65691648, P := 178012294357, Q := 169454638080, lo := 3188497, hi := 6376991, k := 6982447305925, N0 := 495663671903853266697548458915968412475, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (39227, 1), (241486444558704838513859142509, 1)], hprime := hprime_2141, heq := rfl },
  { C := 125067215, D := 65691648, P := 7801060301, Q := 7426036800, lo := 3197743, hi := 6395482, k := 305108161085, N0 := 951906656671561744471994900572990915, pe := [(5, 1), (7, 2), (13, 1), (298871791733614362471583956223859, 1)], hprime := hprime_2142, heq := rfl },
  { C := 125067215, D := 65691648, P := 7293656173, Q := 6943023360, lo := 31987701, hi := 63975399, k := 28517126365, N0 := 832103875784411054059500773838892835, pe := [(5, 1), (7, 1), (13, 1), (37, 1), (49427019648613665224799570765601, 1)], hprime := hprime_2143, heq := rfl },
  { C := 125067215, D := 65691648, P := 177981607579, Q := 169425426240, lo := 3205373, hi := 6410743, k := 6944487664555, N0 := 495492795134707985173998767349165429845, pe := [(5, 1), (7, 1), (23, 1), (1063, 1), (885839, 1), (653662246724133771539142697, 1)], hprime := hprime_2144, heq := rfl },
  { C := 125067215, D := 65691648, P := 177971378653, Q := 169415688960, lo := 3211040, hi := 6422076, k := 6931834450765, N0 := 495435842758191910379589898810150112435, pe := [(5, 1), (7, 1), (23, 1), (167, 1), (649580760911, 1), (5673380579076485956991, 1)], hprime := hprime_2145, heq := rfl },
  { C := 125067215, D := 65691648, P := 9052368557, Q := 8617190400, lo := 3212389, hi := 6424775, k := 352433999645, N0 := 1281774266531185404084175037679792355, pe := [(5, 1), (7, 4), (13, 1), (208111, 1), (240007, 1), (32126153, 1), (5118330948307, 1)], hprime := hprime_2146, heq := rfl },
  { C := 125067215, D := 65691648, P := 64886338789, Q := 61767014400, lo := 32194719, hi := 64389435, k := 252064759765, N0 := 65855721358644184583034801890118664235, pe := [(5, 1), (7, 1), (13, 1), (144737849139877328753922641516744317, 1)], hprime := hprime_2147, heq := rfl },
  { C := 125067215, D := 65691648, P := 177954330443, Q := 169399460160, lo := 3220530, hi := 6441057, k := 6910745761115, N0 := 495340929404589955033472557152442002085, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (1213908715745021, 1), (10785106717317999931, 1)], hprime := hprime_2148, heq := rfl },
  { C := 125067215, D := 65691648, P := 177950920801, Q := 169396214400, lo := 3222435, hi := 6444867, k := 6906528023185, N0 := 495321947824958289360933704706997992815, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (461, 1), (21348843641, 1), (3677625385038194893399, 1)], hprime := hprime_2149, heq := rfl },
  { C := 125067215, D := 65691648, P := 123646874917, Q := 117702748800, lo := 3224201, hi := 6448400, k := 4796281498645, N0 := 239140636907680011428493322906406245355, pe := [(5, 1), (7, 1), (13, 1), (47, 1), (55647731691387853, 1), (200954002480226591, 1)], hprime := hprime_2150, heq := rfl },
  { C := 125067215, D := 65691648, P := 6663845579, Q := 6343491840, lo := 3226185, hi := 6452366, k := 258332712155, N0 := 694603459527297863105230554041918245, pe := [(5, 1), (7, 1), (582887, 1), (34047445095449662657242830161, 1)], hprime := hprime_2151, heq := rfl },
  { C := 125067215, D := 65691648, P := 123643451171, Q := 117699489600, lo := 3228192, hi := 6456380, k := 4790220262835, N0 := 239127393530008932399681684114049561165, pe := [(5, 1), (7, 1), (197, 1), (4237052321, 1), (7438141397, 1), (1100441101106071, 1)], hprime := hprime_2152, heq := rfl },
  { C := 125067215, D := 65691648, P := 10336608769, Q := 9839692800, lo := 3228635, hi := 6457267, k := 400408060465, N0 := 1671257043274739917491236205904387535, pe := [(5, 1), (7, 1), (133723, 1), (152909, 1), (2344379, 1), (996112120219247617, 1)], hprime := hprime_2153, heq := rfl },
  { C := 125067215, D := 65691648, P := 177930462949, Q := 169376739840, lo := 3233914, hi := 6467825, k := 6881221595605, N0 := 495208065984789373102492901237017226795, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (79, 1), (1530044167, 1), (75960176987844661122749, 1)], hprime := hprime_2154, heq := rfl },
  { C := 125067215, D := 65691648, P := 123636603679, Q := 117692971200, lo := 3236203, hi := 6472402, k := 4778097791215, N0 := 239100907874805447651728170398122880785, pe := [(5, 1), (7, 1), (21944789, 1), (600037909, 1), (7374020323, 1), (70355613137, 1)], hprime := hprime_2155, heq := rfl },
  { C := 125067215, D := 65691648, P := 50420511247, Q := 47996625600, lo := 3237696, hi := 6475390, k := 1947667510495, N0 := 39765054517947248870318119354299337505, pe := [(5, 1), (7, 1), (11689, 1), (44577443018219, 1), (2180424361546027673, 1)], hprime := hprime_2156, heq := rfl },
  { C := 125067215, D := 65691648, P := 7746687919, Q := 7374276000, lo := 324008452, hi := 648016901, k := 2990220415, N0 := 938683276066448893983943189421939585, pe := [(5, 1), (7, 1), (13, 1), (1112513, 1), (8729551632073, 1), (212427457515263, 1)], hprime := hprime_2157, heq := rfl },
  { C := 125067215, D := 65691648, P := 123633179933, Q := 117689712000, lo := 3240223, hi := 6480444, k := 4772036555405, N0 := 239087665597273041932586295474552884595, pe := [(5, 1), (7, 1), (23, 1), (884761454424179, 1), (335687444130639913901, 1)], hprime := hprime_2158, heq := rfl },
  { C := 125067215, D := 65691648, P := 14897958809, Q := 14181763200, lo := 3241100, hi := 6482196, k := 574881160265, N0 := 3471687537898737050149149097329271735, pe := [(5, 1), (23, 1), (2339, 1), (1637549, 1), (7881670306018565056604299, 1)], hprime := hprime_2159, heq := rfl },
  { C := 125067215, D := 65691648, P := 85362949109, Q := 81259261440, lo := 3245745, hi := 6491487, k := 3289263544805, N0 := 113979281042921305336491917036763309595, pe := [(5, 1), (7, 2), (89, 1), (5227208486261009187640078745093479, 1)], hprime := hprime_2160, heq := rfl },
  { C := 125067215, D := 65691648, P := 3663637451, Q := 3487513920, lo := 3252209, hi := 6504415, k := 140889211355, N0 := 209948159343446992003531770495057445, pe := [(5, 1), (23, 1), (367, 1), (7232911529, 1), (687756991358216276801, 1)], hprime := hprime_2161, heq := rfl },
  { C := 125067215, D := 65691648, P := 2478694319, Q := 2359535040, lo := 3253980, hi := 6507957, k := 95269040255, N0 := 96102134639718084815590573913526145, pe := [(5, 1), (23, 1), (43, 1), (197, 1), (3797, 1), (25981242421860816548869129, 1)], hprime := hprime_2162, heq := rfl },
  { C := 125067215, D := 65691648, P := 177892956887, Q := 169341036480, lo := 3255179, hi := 6510356, k := 6834826478375, N0 := 494999316616744968158688623325428088025, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (229, 1), (491, 1), (49638792165031, 1), (1296139104037937, 1)], hprime := hprime_2163, heq := rfl },
  { C := 125067215, D := 65691648, P := 43153562761, Q := 41079024000, lo := 3255702, hi := 6511401, k := 1657737123385, N0 := 29128653228630848494218661957791836615, pe := [(5, 1), (7, 2), (307, 1), (441839, 1), (876499955200396647121768199, 1)], hprime := hprime_2164, heq := rfl },
  { C := 125067215, D := 65691648, P := 84091780271, Q := 80049177600, lo := 325693749, hi := 651387494, k := 32291454335, N0 := 110609913617721373402143665278895489665, pe := [(5, 1), (7, 1), (1931, 1), (9283, 1), (176301247181628661549554433003, 1)], hprime := hprime_2165, heq := rfl },
  { C := 125067215, D := 65691648, P := 123616061203, Q := 117673416000, lo := 3260481, hi := 6520960, k := 4741730376355, N0 := 239021459710304379885225740200636343645, pe := [(5, 1), (7, 1), (1427, 1), (2861, 1), (1672734518353302088328099323801, 1)], hprime := hprime_2166, heq := rfl },
  { C := 125067215, D := 65691648, P := 65562220099, Q := 62410420800, lo := 3263620, hi := 6527237, k := 2512452002515, N0 := 67234842843777045400095200380257885485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1670287, 1), (1669229405970447913633219697, 1)], hprime := hprime_2167, heq := rfl },
  { C := 125067215, D := 65691648, P := 177858860467, Q := 169308578880, lo := 3274764, hi := 6549525, k := 6792649099075, N0 := 494809582652082716184646290328308955325, pe := [(5, 2), (7, 1), (23, 1), (51031, 1), (63601, 1), (23645603, 1), (1601857210220576081, 1)], hprime := hprime_2168, heq := rfl },
  { C := 125067215, D := 65691648, P := 172901240999, Q := 164589243840, lo := 32761171, hi := 65522338, k := 660058148855, N0 := 467609356283832613340176678713865793545, pe := [(5, 1), (7, 1), (23, 1), (76369, 1), (9851824582423, 1), (772064418049672387, 1)], hprime := hprime_2169, heq := rfl },
  { C := 125067215, D := 65691648, P := 177852041183, Q := 169302087360, lo := 3278710, hi := 6557417, k := 6784213623215, N0 := 494771640223505167376576287273275579985, pe := [(5, 1), (7, 1), (23, 1), (45410095637, 1), (3366872366677, 1), (4020035129573, 1)], hprime := hprime_2170, heq := rfl },
  { C := 125067215, D := 65691648, P := 85345724599, Q := 81242864640, lo := 3289222, hi := 6578441, k := 3245131131655, N0 := 113933287810040523354573494724174058745, pe := [(5, 1), (7, 1), (12241, 1), (5999921, 1), (44322082288412173370625587, 1)], hprime := hprime_2171, heq := rfl },
  { C := 125067215, D := 65691648, P := 177831583331, Q := 169282612800, lo := 3290608, hi := 6581212, k := 6758907195635, N0 := 494657821666482324125843205196956356365, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (54503, 1), (53638133, 1), (11062705183596785101153, 1)], hprime := hprime_2172, heq := rfl },
  { C := 125067215, D := 65691648, P := 10334349833, Q := 9837542400, lo := 3292104, hi := 6584205, k := 392602725305, N0 := 1670526648650844910744633410673562695, pe := [(5, 1), (7, 1), (1501542844049, 1), (31786860433426309024573, 1)], hprime := hprime_2173, heq := rfl },
  { C := 125067215, D := 65691648, P := 177828173689, Q := 169279367040, lo := 3292599, hi := 6585195, k := 6754689457705, N0 := 494638853179915363213519743384683700695, pe := [(5, 1), (7, 1), (23, 2), (146681, 1), (3810083, 1), (6638105711, 1), (7201318963721, 1)], hprime := hprime_2174, heq := rfl },
  { C := 125067215, D := 65691648, P := 85342279697, Q := 81239585280, lo := 3298060, hi := 6596116, k := 3236304649025, N0 := 113924090277248044335940691674812253375, pe := [(5, 3), (7, 1), (103, 1), (25043475827, 1), (50474925470567956616281, 1)], hprime := hprime_2175, heq := rfl },
  { C := 125067215, D := 65691648, P := 177807715837, Q := 169259892480, lo := 3304601, hi := 6609199, k := 6729383030125, N0 := 494525049898134675516371283713731056275, pe := [(5, 2), (7, 1), (23, 1), (173, 1), (2089819486591, 1), (339834552275629588937, 1)], hprime := hprime_2176, heq := rfl },
  { C := 125067215, D := 65691648, P := 177790667627, Q := 169243663680, lo := 3314672, hi := 6629340, k := 6708294340475, N0 := 494430223831630751905023212943831969925, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (20441, 1), (298141297, 1), (15323183851, 1), (101186479627, 1)], hprime := hprime_2177, heq := rfl },
  { C := 125067215, D := 65691648, P := 177780438701, Q := 169233926400, lo := 3320745, hi := 6641486, k := 6695641126685, N0 := 494373332556083299324952834026282969315, pe := [(5, 1), (7, 1), (23, 1), (44971, 1), (7884229051, 1), (1732077730471980380623, 1)], hprime := hprime_2178, heq := rfl },
  { C := 125067215, D := 65691648, P := 43146531917, Q := 41072330880, lo := 3327612, hi := 6655221, k := 1621649179325, N0 := 29119162169700833066714483087507275075, pe := [(5, 2), (7, 1), (8025501101, 1), (1826335462687, 1), (11352411257567, 1)], hprime := hprime_2179, heq := rfl },
  { C := 125067215, D := 65691648, P := 7173913213, Q := 6829038720, lo := 3331142, hi := 6662281, k := 269343609325, N0 := 805006385740668277576899184331501075, pe := [(5, 2), (7, 1), (17, 1), (41, 1), (4861, 1), (257627, 1), (5270010752105408172811, 1)], hprime := hprime_2180, heq := rfl },
  { C := 125067215, D := 65691648, P := 31555402811, Q := 30038426880, lo := 3337816, hi := 6675629, k := 1182374455115, N0 := 15575232741431315972450009339762940085, pe := [(5, 1), (7, 1), (23, 1), (509, 1), (38012014158638460438687499151333, 1)], hprime := hprime_2181, heq := rfl },
  { C := 125067215, D := 65691648, P := 123551010029, Q := 117611491200, lo := 3339882, hi := 6679761, k := 4626566895965, N0 := 238769960950362635640157684187541776035, pe := [(5, 1), (7, 1), (6821998884296075304004505262501193601, 1)], hprime := hprime_2182, heq := rfl },
  { C := 125067215, D := 65691648, P := 85325055187, Q := 81223188480, lo := 3342981, hi := 6685959, k := 3192172235875, N0 := 113878108182204036131531083493783450525, pe := [(5, 2), (7, 1), (43, 1), (15133303412917479884588848304821721, 1)], hprime := hprime_2183, heq := rfl },
  { C := 125067215, D := 65691648, P := 123544162537, Q := 117604972800, lo := 3348471, hi := 6696938, k := 4614444424345, N0 := 238743495097655270466259920109775479655, pe := [(5, 1), (7, 1), (307, 1), (62731, 1), (95101, 1), (647531, 1), (5751713809689229379, 1)], hprime := hprime_2184, heq := rfl },
  { C := 125067215, D := 65691648, P := 123540738791, Q := 117601713600, lo := 3352782, hi := 6705561, k := 4608383188535, N0 := 238730262721370924534145920005285675465, pe := [(5, 1), (7, 1), (89, 1), (829, 1), (155291, 1), (753799, 1), (789756212401551144131, 1)], hprime := hprime_2185, heq := rfl },
  { C := 125067215, D := 65691648, P := 176415487, Q := 167934592, lo := 3359586, hi := 6719170, k := 6567416527, N0 := 486811134777060387964222226378033, pe := [(7, 1), (23, 1), (83, 1), (1074259, 1), (144691231, 1), (234371782191479, 1)], hprime := hprime_2186, heq := rfl },
  { C := 125067215, D := 65691648, P := 177715655503, Q := 169172256960, lo := 3359746, hi := 6719489, k := 6615504106015, N0 := 494013097156797302286868674279939657185, pe := [(5, 1), (7, 1), (23, 1), (641, 1), (1082615293, 1), (22793771807, 1), (38796647535887, 1)], hprime := hprime_2187, heq := rfl },
  { C := 125067215, D := 65691648, P := 3378083029, Q := 3215687040, lo := 3359906, hi := 6719809, k := 125743889605, N0 := 178495687105101840755563488850772795, pe := [(5, 1), (23, 1), (61, 1), (7741, 1), (3287024825465387036370998033, 1)], hprime := hprime_2188, heq := rfl },
  { C := 125067215, D := 65691648, P := 172887602431, Q := 164576260800, lo := 33617852, hi := 67235701, k := 643187197135, N0 := 467535588138804785292191491633167874865, pe := [(5, 1), (7, 1), (23, 2), (331, 1), (18059, 1), (18743, 1), (417133, 1), (4233169, 1), (127640943289, 1)], hprime := hprime_2189, heq := rfl },
  { C := 125067215, D := 65691648, P := 177708836219, Q := 169165765440, lo := 3363906, hi := 6727809, k := 6607068630155, N0 := 493975185278704064585967916035639440245, pe := [(5, 1), (7, 1), (23, 1), (17299, 1), (45455933, 1), (154803821, 1), (5040991920825187, 1)], hprime := hprime_2190, heq := rfl },
  { C := 125067215, D := 65691648, P := 123530467553, Q := 117591936000, lo := 3365784, hi := 6731564, k := 4590199481105, N0 := 238690567792795233357143447429389638895, pe := [(5, 1), (7, 1), (41, 1), (179, 1), (1724819, 1), (538749398072023527354882517, 1)], hprime := hprime_2191, heq := rfl },
  { C := 125067215, D := 65691648, P := 177698607293, Q := 169156028160, lo := 3370167, hi := 6740331, k := 6594415416365, N0 := 493918320189286021526328318384433146835, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (106507379863, 1), (133971092274860077329283, 1)], hprime := hprime_2192, heq := rfl },
  { C := 125067215, D := 65691648, P := 85314720481, Q := 81213350400, lo := 3370535, hi := 6741068, k := 3165692787985, N0 := 113850523380312340719888844237790348015, pe := [(5, 1), (7, 2), (13, 1), (32497, 1), (258724918681, 1), (4251518422161065767, 1)], hprime := hprime_2193, heq := rfl },
  { C := 125067215, D := 65691648, P := 177695197651, Q := 169152782400, lo := 3372259, hi := 6744515, k := 6590197678435, N0 := 493899365886872490770904863091429457565, pe := [(5, 1), (7, 1), (23, 1), (71, 1), (841933, 1), (71430199, 1), (143689438340519735869, 1)], hprime := hprime_2194, heq := rfl },
  { C := 125067215, D := 65691648, P := 14947420963, Q := 14228847360, lo := 3379536, hi := 6759069, k := 553162670515, N0 := 3494778200539263000507221866093444685, pe := [(5, 1), (7, 1), (13, 1), (4993, 1), (1538319889841057920872615889099, 1)], hprime := hprime_2195, heq := rfl },
  { C := 125067215, D := 65691648, P := 85311275579, Q := 81210071040, lo := 3379823, hi := 6759642, k := 3156866305355, N0 := 113841329188870893834508685427896677045, pe := [(5, 1), (7, 1), (41, 1), (79331936716983201278403265106548207, 1)], hprime := hprime_2196, heq := rfl },
  { C := 125067215, D := 65691648, P := 10330961429, Q := 9834316800, lo := 3392184, hi := 6784366, k := 380894722565, N0 := 1669431356036615908584600785125885435, pe := [(5, 1), (7, 2), (79, 1), (13723, 1), (9376753, 1), (670307148999567433763, 1)], hprime := hprime_2197, heq := rfl },
  { C := 125067215, D := 65691648, P := 177654281947, Q := 169113833280, lo := 3397576, hi := 6795149, k := 6539584823275, N0 := 493671942626216982019623412613923119125, pe := [(5, 3), (7, 1), (23, 1), (89923, 1), (272792087268157294833750262451, 1)], hprime := hprime_2198, heq := rfl },
  { C := 125067215, D := 65691648, P := 14916589619, Q := 14199494400, lo := 34006565, hi := 68013127, k := 54859301315, N0 := 3480375111619525840188572134730202685, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (44657, 1), (1715603, 1), (2321880481487541399419, 1)], hprime := hprime_2199, heq := rfl },
  { C := 125067215, D := 65691648, P := 65531025577, Q := 62380725120, lo := 3403387, hi := 6806771, k := 2408126437465, N0 := 67170876506859116036686328198103476135, pe := [(5, 1), (7, 1), (23, 1), (179, 1), (44838456382381, 1), (10396363384018578493, 1)], hprime := hprime_2200, heq := rfl },
  { C := 125067215, D := 65691648, P := 85300940873, Q := 81200232960, lo := 3407999, hi := 6815995, k := 3130386857465, N0 := 113813748842113907933869971824527753735, pe := [(5, 1), (7, 1), (29, 1), (5981, 1), (18747997368038840224564976584229, 1)], hprime := hprime_2201, heq := rfl },
  { C := 125067215, D := 65691648, P := 121188625289, Q := 115362643200, lo := 34112628, hi := 68225253, k := 444314187065, N0 := 229726284738153911717146375760924084935, pe := [(5, 1), (7, 1), (6563608135375826049061325021740688141, 1)], hprime := hprime_2202, heq := rfl },
  { C := 125067215, D := 65691648, P := 123492806347, Q := 117556084800, lo := 3414352, hi := 6828700, k := 4523525887195, N0 := 238545047958243647322991653949962496805, pe := [(5, 1), (7, 1), (6815572798806961352085475827141785623, 1)], hprime := hprime_2203, heq := rfl },
  { C := 125067215, D := 65691648, P := 14623057171, Q := 13920076800, lo := 3415923, hi := 6831842, k := 535394384035, N0 := 3344748296004911260730841189746607965, pe := [(5, 1), (7, 1), (8256759481, 1), (11574060895030175859205879, 1)], hprime := hprime_2204, heq := rfl },
  { C := 125067215, D := 65691648, P := 65527559519, Q := 62377425600, lo := 3419668, hi := 6839333, k := 2396534708015, N0 := 67163771015278424025456576247744587985, pe := [(5, 1), (7, 1), (19, 1), (160406977, 1), (21985746551, 1), (28638413509154767, 1)], hprime := hprime_2205, heq := rfl },
  { C := 125067215, D := 65691648, P := 20068900703, Q := 19104120000, lo := 3420762, hi := 6841521, k := 733743767855, N0 := 6299908668708882525696779318326632145, pe := [(5, 1), (7, 1), (19, 1), (83, 1), (82223, 1), (1388165342039833355230882157, 1)], hprime := hprime_2206, heq := rfl },
  { C := 125067215, D := 65691648, P := 177613366243, Q := 169074884160, lo := 3423288, hi := 6846573, k := 6488971968115, N0 := 493444571737820292309203524669102195085, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (417554303, 1), (8686460062143753223765471, 1)], hprime := hprime_2207, heq := rfl },
  { C := 125067215, D := 65691648, P := 27974157443, Q := 26629344000, lo := 3424443, hi := 6848883, k := 1021670292755, N0 := 12240555140638360043551938805140587245, pe := [(5, 1), (7, 1), (17, 1), (31, 1), (37, 1), (181, 1), (1123, 1), (12415993, 1), (7106912047407214027, 1)], hprime := hprime_2208, heq := rfl },
  { C := 125067215, D := 65691648, P := 10329831961, Q := 9833241600, lo := 3426926, hi := 6853849, k := 376992054985, N0 := 1669066338317636509987222327889609015, pe := [(5, 1), (7, 1), (13, 1), (4013567, 1), (1452802661, 1), (629107782684312259, 1)], hprime := hprime_2209, heq := rfl },
  { C := 125067215, D := 65691648, P := 177606546959, Q := 169068392640, lo := 3427612, hi := 6855221, k := 6480536492255, N0 := 493406681681501562541995084146754234145, pe := [(5, 1), (7, 1), (23, 1), (612927554883852872722975259809632589, 1)], hprime := hprime_2210, heq := rfl },
  { C := 125067215, D := 65691648, P := 6710239867, Q := 6387655680, lo := 3428179, hi := 6856354, k := 244803860875, N0 := 704308897197378466044055812767057525, pe := [(5, 2), (7, 1), (23, 1), (41, 1), (157, 1), (2003, 1), (13571655639381386681660131, 1)], hprime := hprime_2211, heq := rfl },
  { C := 125067215, D := 65691648, P := 177596318033, Q := 169058655360, lo := 3434120, hi := 6868237, k := 6467883278465, N0 := 493349849324745281382893963078476324735, pe := [(5, 1), (7, 1), (23, 1), (595927, 1), (1028409445591344901342326368101, 1)], hprime := hprime_2212, heq := rfl },
  { C := 125067215, D := 65691648, P := 84198572233, Q := 80150837760, lo := 34423191, hi := 68846378, k := 305912415865, N0 := 110891031968184372587590998099974355335, pe := [(5, 1), (7, 1), (12022267, 1), (263537251259765073752826432343, 1)], hprime := hprime_2213, heq := rfl },
  { C := 125067215, D := 65691648, P := 177575860181, Q := 169039180800, lo := 3447212, hi := 6894421, k := 6442576850885, N0 := 493236194431031247634853263916799021115, pe := [(5, 1), (7, 1), (23, 1), (612715769479541922527768029710309343, 1)], hprime := hprime_2214, heq := rfl },
  { C := 125067215, D := 65691648, P := 50392557119, Q := 47970014400, lo := 3452574, hi := 6905146, k := 1825437708815, N0 := 39720972913070708902727339400234995185, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (523, 1), (3011, 1), (352036621, 1), (4684574045821053611, 1)], hprime := hprime_2215, heq := rfl },
  { C := 125067215, D := 65691648, P := 177555402329, Q := 169019706240, lo := 3460407, hi := 6920812, k := 6417270423305, N0 := 493122552630381918647027955388293071095, pe := [(5, 1), (7, 1), (23, 1), (13616183773, 1), (44988714147318016218827623, 1)], hprime := hprime_2216, heq := rfl },
  { C := 125067215, D := 65691648, P := 33761116793, Q := 32138104320, lo := 3460529, hi := 6921056, k := 1220163197225, N0 := 17828741670460325298612596656320489175, pe := [(5, 2), (7, 1), (83, 1), (55229, 1), (171805433, 1), (129360140347506390551, 1)], hprime := hprime_2217, heq := rfl },
  { C := 125067215, D := 65691648, P := 177551992687, Q := 169016460480, lo := 3462617, hi := 6925230, k := 6413052685375, N0 := 493103613603210543445189122500655961025, pe := [(5, 2), (7, 1), (23, 1), (43, 1), (354816541, 1), (8029712338593428118563287, 1)], hprime := hprime_2218, heq := rfl },
  { C := 125067215, D := 65691648, P := 18464129953, Q := 17576496000, lo := 3467402, hi := 6934800, k := 665991025105, N0 := 5332670864595592941174466049329294895, pe := [(5, 1), (7, 1), (152362024702731226890699029980836997, 1)], hprime := hprime_2219, heq := rfl },
  { C := 125067215, D := 65691648, P := 6703420543, Q := 6381164160, lo := 3473401, hi := 6946799, k := 241371073615, N0 := 702878105117468296582958816177009585, pe := [(5, 1), (7, 1), (23, 1), (35491, 1), (38520169, 1), (14143029847, 1), (45158057969, 1)], hprime := hprime_2220, heq := rfl },
  { C := 125067215, D := 65691648, P := 123441450157, Q := 117507196800, lo := 3482935, hi := 6965868, k := 4432607350045, N0 := 238346683329232522404955677949151113955, pe := [(5, 1), (7, 1), (353, 1), (1061, 1), (54899058139, 1), (331196764653609164599, 1)], hprime := hprime_2221, heq := rfl },
  { C := 125067215, D := 65691648, P := 8308932613, Q := 7909493760, lo := 3483079, hi := 6966156, k := 298349650165, N0 := 1079885118544606605842595130818273035, pe := [(5, 1), (7, 1), (30853860529845903024074146594807801, 1)], hprime := hprime_2222, heq := rfl },
  { C := 125067215, D := 65691648, P := 177511076983, Q := 168977511360, lo := 3489357, hi := 6978712, k := 6362439830215, N0 := 492876373645460901336923140887548572985, pe := [(5, 1), (7, 1), (23, 1), (101, 2), (60020467320578228700867000724877, 1)], hprime := hprime_2223, heq := rfl },
  { C := 125067215, D := 65691648, P := 177504257699, Q := 168971019840, lo := 3493855, hi := 6987708, k := 6354004354355, N0 := 492838505410916679503407018087152868045, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (1439, 1), (74311, 1), (361503356231, 1), (428036490091963, 1)], hprime := hprime_2224, heq := rfl },
  { C := 125067215, D := 65691648, P := 12780199721, Q := 12165811728, lo := 3496864, hi := 6993726, k := 457090848473, N0 := 2554832098104725531055010141108119847, pe := [(7, 1), (17, 1), (23, 1), (97, 1), (9521, 1), (49663, 1), (20351682396516582127001, 1)], hprime := hprime_2225, heq := rfl },
  { C := 125067215, D := 65691648, P := 123431178919, Q := 117497419200, lo := 3496991, hi := 6993979, k := 4414423642615, N0 := 238307020304678357208376357568069029385, pe := [(5, 1), (7, 1), (367219, 1), (68468229941, 1), (270803671402635611309, 1)], hprime := hprime_2226, heq := rfl },
  { C := 125067215, D := 65691648, P := 2264362883, Q := 2155507200, lo := 3497928, hi := 6995853, k := 80961550355, N0 := 80200880649698219061981333987313645, pe := [(5, 1), (7, 1), (251, 1), (1259, 1), (3187, 1), (1446871, 1), (259982249, 1), (6048616771, 1)], hprime := hprime_2227, heq := rfl },
  { C := 125067215, D := 65691648, P := 172867144579, Q := 164556786240, lo := 34990591, hi := 69981179, k := 617880769555, N0 := 467424946832150297187059869873097124845, pe := [(5, 1), (7, 1), (23, 1), (5099, 1), (113875683048838049401249025779771, 1)], hprime := hprime_2228, heq := rfl },
  { C := 125067215, D := 65691648, P := 177494028773, Q := 168961282560, lo := 3500625, hi := 7001247, k := 6341351140565, N0 := 492781705786822160244844373601803342635, pe := [(5, 1), (7, 1), (23, 1), (360944352799, 1), (1695971089631405726206993, 1)], hprime := hprime_2229, heq := rfl },
  { C := 125067215, D := 65691648, P := 123427755173, Q := 117494160000, lo := 3501702, hi := 7003401, k := 4408362406805, N0 := 238293800029919417682629760020232793195, pe := [(5, 1), (7, 1), (4297, 1), (143263, 1), (1406241971, 1), (7864755898568104117, 1)], hprime := hprime_2230, heq := rfl },
  { C := 125067215, D := 65691648, P := 177483799847, Q := 168951545280, lo := 3507422, hi := 7014841, k := 6328697926775, N0 := 492724909435993817176335576774746655625, pe := [(5, 4), (7, 1), (23, 1), (53, 1), (29599167375929, 1), (3121355689227208157, 1)], hprime := hprime_2231, heq := rfl },
  { C := 125067215, D := 65691648, P := 65506763171, Q := 62357628480, lo := 3520759, hi := 7041516, k := 2326984331315, N0 := 67121145958383732547170580039089319885, pe := [(5, 1), (7, 1), (11657, 1), (169299737, 1), (9414773917, 1), (103213936691387, 1)], hprime := hprime_2232, heq := rfl },
  { C := 125067215, D := 65691648, P := 123410636443, Q := 117477864000, lo := 3525453, hi := 7050903, k := 4378056227755, N0 := 238227704156818086602245591624985052245, pe := [(5, 1), (7, 1), (12547, 1), (3925903, 1), (21608347, 1), (320448263, 1), (19955623007, 1)], hprime := hprime_2233, heq := rfl },
  { C := 125067215, D := 65691648, P := 85259602049, Q := 81160880640, lo := 3525639, hi := 7051275, k := 3024469065905, N0 := 113703460868596285663841559805733404495, pe := [(5, 1), (7, 1), (286987, 1), (11319921496553232193577863388111, 1)], hprime := hprime_2234, heq := rfl },
  { C := 125067215, D := 65691648, P := 177453113069, Q := 168922333440, lo := 3527976, hi := 7055950, k := 6290738285405, N0 := 492554540023105845111132272243333624995, pe := [(5, 1), (7, 1), (23, 1), (71, 1), (2843, 1), (3031260342018809673167742310003, 1)], hprime := hprime_2235, heq := rfl },
  { C := 125067215, D := 65691648, P := 123407212697, Q := 117474604800, lo := 3530243, hi := 7060482, k := 4371994991945, N0 := 238214486082336493695838521814722192055, pe := [(5, 1), (7, 1), (40813, 1), (7604340349, 1), (21930072017842153852229, 1)], hprime := hprime_2236, heq := rfl },
  { C := 125067215, D := 65691648, P := 177449703427, Q := 168919087680, lo := 3530276, hi := 7060548, k := 6286520547475, N0 := 492535611906821723876139598216672642925, pe := [(5, 2), (7, 1), (23, 1), (226668511, 1), (44682986783, 1), (12081987027702869, 1)], hprime := hprime_2237, heq := rfl },
  { C := 125067215, D := 65691648, P := 10326443557, Q := 9830016000, lo := 3535605, hi := 7071207, k := 365284052245, N0 := 1667971524617989120562984210019627755, pe := [(5, 1), (7, 1), (23, 1), (2089, 1), (991868988174073077589493745719, 1)], hprime := hprime_2238, heq := rfl },
  { C := 125067215, D := 65691648, P := 50382074321, Q := 47960035200, lo := 3540764, hi := 7081524, k := 1779601533185, N0 := 39704448613961893963705472814509954815, pe := [(5, 1), (7, 1), (3001, 1), (48889, 1), (602535931, 1), (12832492677072485951, 1)], hprime := hprime_2239, heq := rfl },
  { C := 125067215, D := 65691648, P := 20430178189, Q := 19448029440, lo := 3546449, hi := 7092895, k := 720480260605, N0 := 6528770306044245657308996627644001795, pe := [(5, 1), (7, 1), (35089, 1), (81871128598867, 1), (64932418127679499, 1)], hprime := hprime_2240, heq := rfl },
  { C := 125067215, D := 65691648, P := 123386670221, Q := 117455049600, lo := 3559262, hi := 7118521, k := 4335627577085, N0 := 238135185336417649425084450034651846915, pe := [(5, 1), (7, 1), (37, 1), (38603, 1), (55547, 1), (25713551, 1), (3335109357798202507, 1)], hprime := hprime_2241, heq := rfl },
  { C := 125067215, D := 65691648, P := 177401968439, Q := 168873647040, lo := 3562791, hi := 7125578, k := 6227472216455, N0 := 492270656466949415470203717856835341945, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (167, 1), (331, 1), (20117, 1), (153487, 1), (87386618312210667683, 1)], hprime := hprime_2242, heq := rfl },
  { C := 125067215, D := 65691648, P := 50015176391, Q := 47610763200, lo := 35675965, hi := 71351927, k := 175335386135, N0 := 39128263988896546966783314209183781865, pe := [(5, 1), (7, 1), (13, 1), (1663, 1), (51711476001792797297064505704881, 1)], hprime := hprime_2243, heq := rfl },
  { C := 125067215, D := 65691648, P := 123379822729, Q := 117448531200, lo := 3569043, hi := 7138084, k := 4323505105465, N0 := 238108754688147830160619129758059566535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (179, 1), (1201, 1), (3988703, 1), (309505363, 1), (63607211419657, 1)], hprime := hprime_2244, heq := rfl },
  { C := 125067215, D := 65691648, P := 177391739513, Q := 168863909760, lo := 3569839, hi := 7139674, k := 6214819002665, N0 := 492213889575516658112179549954414200535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (79, 1), (35543, 1), (118751, 1), (141057500400175879899217, 1)], hprime := hprime_2245, heq := rfl },
  { C := 125067215, D := 65691648, P := 640556569, Q := 609762816, lo := 3574936, hi := 7149869, k := 22409536201, N0 := 6418034661498685809097154167938359, pe := [(13, 1), (31, 1), (1627, 1), (9788349306291757438597662839, 1)], hprime := hprime_2246, heq := rfl },
  { C := 125067215, D := 65691648, P := 177381510587, Q := 168854172480, lo := 3576915, hi := 7153827, k := 6202165788875, N0 := 492157125957350076944209229710285897525, pe := [(5, 2), (7, 1), (23, 1), (11231893, 1), (147154831, 1), (73979332958338342727, 1)], hprime := hprime_2247, heq := rfl },
  { C := 125067215, D := 65691648, P := 177357643093, Q := 168831452160, lo := 3593540, hi := 7187077, k := 6172641623365, N0 := 492024690244329850513599001145125339835, pe := [(5, 1), (7, 1), (23, 2), (89, 1), (131, 1), (3671, 1), (620894043384970183267624301, 1)], hprime := hprime_2248, heq := rfl },
  { C := 125067215, D := 65691648, P := 7794865979, Q := 7420140000, lo := 3601477, hi := 7202951, k := 270689661515, N0 := 950395527391214461066432570628738485, pe := [(5, 1), (7, 1), (13, 1), (151, 1), (521, 1), (4557803, 1), (5825359963409709789959, 1)], hprime := hprime_2249, heq := rfl },
  { C := 125067215, D := 65691648, P := 8136564103, Q := 7745411520, lo := 3604193, hi := 7208383, k := 282342786775, N0 := 1035545484585978750274475945898211625, pe := [(5, 3), (7, 1), (1183480553812547143170829652455099, 1)], hprime := hprime_2250, heq := rfl },
  { C := 125067215, D := 65691648, P := 43121923963, Q := 41048904960, lo := 3606629, hi := 7213254, k := 1495341375115, N0 := 29085955642127013992582222833129972085, pe := [(5, 1), (7, 1), (53, 1), (239, 1), (10733, 1), (270601, 1), (20050451, 1), (1126592485832971, 1)], hprime := hprime_2251, heq := rfl },
  { C := 125067215, D := 65691648, P := 177337185241, Q := 168811977600, lo := 3607917, hi := 7215832, k := 6147335195785, N0 := 491911188103037372301404526037113828215, pe := [(5, 1), (7, 1), (23, 1), (1839776681396509, 1), (332143463424006100007, 1)], hprime := hprime_2252, heq := rfl },
  { C := 125067215, D := 65691648, P := 17389637869, Q := 16553658240, lo := 3610982, hi := 7221962, k := 602294394205, N0 := 4730076390781139357823714955369964195, pe := [(5, 1), (7, 1), (135145039736603981652106141581998977, 1)], hprime := hprime_2253, heq := rfl },
  { C := 125067215, D := 65691648, P := 10324184621, Q := 9827865600, lo := 3612012, hi := 7224022, k := 357478717085, N0 := 1667241848365966532920073176305346915, pe := [(5, 1), (7, 1), (9698704091, 1), (4911530544177395099725459, 1)], hprime := hprime_2254, heq := rfl },
  { C := 125067215, D := 65691648, P := 123345585269, Q := 117415939200, lo := 3618786, hi := 7237568, k := 4262892747365, N0 := 237976623449572200031687805750831924635, pe := [(5, 1), (7, 1), (31, 1), (383, 1), (572671784600286845379523301971657, 1)], hprime := hprime_2255, heq := rfl },
  { C := 125067215, D := 65691648, P := 85228597931, Q := 81131366400, lo := 3619422, hi := 7238840, k := 2945030722235, N0 := 113620779972643906360473015306053053765, pe := [(5, 1), (7, 1), (132952676960109817, 1), (24417018697505403887, 1)], hprime := hprime_2256, heq := rfl },
  { C := 125067215, D := 65691648, P := 177316727389, Q := 168792503040, lo := 3622413, hi := 7244824, k := 6122028768205, N0 := 491797699054809598849425441562273670195, pe := [(5, 1), (7, 1), (23, 1), (1093, 1), (534407, 1), (11958334753, 1), (87463651657999933, 1)], hprime := hprime_2257, heq := rfl },
  { C := 125067215, D := 65691648, P := 14886477743, Q := 14170833600, lo := 3629551, hi := 7259099, k := 512959049855, N0 := 3466338594676275625741201937194422145, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (199, 1), (408268766153075894619140697887, 1)], hprime := hprime_2258, heq := rfl },
  { C := 125067215, D := 65691648, P := 177306498463, Q := 168782765760, lo := 3629706, hi := 7259410, k := 6109375554415, N0 := 491740959440594976408516670812292848785, pe := [(5, 1), (7, 1), (23, 1), (26347, 1), (23185119167602142000610423231671, 1)], hprime := hprime_2259, heq := rfl },
  { C := 125067215, D := 65691648, P := 123335314031, Q := 117406161600, lo := 3633985, hi := 7267968, k := 4244709039935, N0 := 237936991228900887505861873695777104065, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (706141, 1), (485237227, 1), (1555796167, 1), (57703666591, 1)], hprime := hprime_2260, heq := rfl },
  { C := 125067215, D := 65691648, P := 177296269537, Q := 168773028480, lo := 3637030, hi := 7274056, k := 6096722340625, N0 := 491684223099646530157661747720604865775, pe := [(5, 2), (7, 1), (23, 1), (937, 1), (13709, 1), (9509879654846933165225458187, 1)], hprime := hprime_2261, heq := rfl },
  { C := 125067215, D := 65691648, P := 24605568661, Q := 23422694400, lo := 3639466, hi := 7278929, k := 845550193285, N0 := 9470085291723357542856895202192782715, pe := [(5, 1), (7, 1), (9719609, 1), (62054791, 1), (4971251983, 1), (90239349737, 1)], hprime := hprime_2262, heq := rfl },
  { C := 125067215, D := 65691648, P := 85221708127, Q := 81124807680, lo := 3640953, hi := 7281904, k := 2927377756975, N0 := 113602410524083528011477681709918473425, pe := [(5, 2), (7, 1), (19, 1), (31063, 1), (1099898223078381605865525111203, 1)], hprime := hprime_2263, heq := rfl },
  { C := 125067215, D := 65691648, P := 177289450253, Q := 168766536960, lo := 3641929, hi := 7283854, k := 6088286864765, N0 := 491646400690828774984899492136308898435, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (1287471573709, 1), (7080183800247470419489, 1)], hprime := hprime_2264, heq := rfl },
  { C := 125067215, D := 65691648, P := 123328466539, Q := 117399643200, lo := 3644191, hi := 7288379, k := 4232586568315, N0 := 237910571582017801338094192107051703685, pe := [(5, 1), (7, 1), (6797444902343365752516976917344334391, 1)], hprime := hprime_2265, heq := rfl },
  { C := 125067215, D := 65691648, P := 177286040611, Q := 168763291200, lo := 3644383, hi := 7288764, k := 6084069126835, N0 := 491627490031964260096860672287209721165, pe := [(5, 1), (7, 1), (23, 1), (303367766634607, 1), (2013125473733261481479, 1)], hprime := hprime_2266, heq := rfl },
  { C := 125067215, D := 65691648, P := 10323055153, Q := 9826790400, lo := 3651481, hi := 7302959, k := 353576049505, N0 := 1666877070104277940690591972907918495, pe := [(5, 1), (7, 3), (611753, 1), (12614016674687, 1), (125953412784163, 1)], hprime := hprime_2267, heq := rfl },
  { C := 125067215, D := 65691648, P := 177268992401, Q := 168747062400, lo := 3656708, hi := 7313413, k := 6062980437185, N0 := 491532942193085312640089652472201898815, pe := [(5, 1), (7, 1), (23, 1), (91009, 1), (8101019, 1), (828195288885207336676073, 1)], hprime := hprime_2268, heq := rfl },
  { C := 125067215, D := 65691648, P := 177265582759, Q := 168743816640, lo := 3659183, hi := 7318363, k := 6058762699255, N0 := 491514033716398248545420064395297947145, pe := [(5, 1), (7, 1), (23, 1), (201610967, 1), (11442278862137, 1), (264675267972491, 1)], hprime := hprime_2269, heq := rfl },
  { C := 125067215, D := 65691648, P := 121171506559, Q := 115346347200, lo := 36604566, hi := 73209129, k := 414008008015, N0 := 229661388016206488176804824343166263985, pe := [(5, 1), (7, 1), (11456212576544129, 1), (572768172681690783899, 1)], hprime := hprime_2270, heq := rfl },
  { C := 125067215, D := 65691648, P := 6708941069, Q := 6386419200, lo := 3663501, hi := 7326999, k := 229034730365, N0 := 704036265894431909054527442597141635, pe := [(5, 1), (7, 1), (23, 1), (61, 1), (499, 1), (5719022058053, 1), (5023969546803821, 1)], hprime := hprime_2271, heq := rfl },
  { C := 125067215, D := 65691648, P := 65479034707, Q := 62331232320, lo := 3665338, hi := 7330674, k := 2234250495715, N0 := 67064333596096038813702626410210457885, pe := [(5, 1), (7, 1), (113, 1), (73609, 1), (1310446331, 1), (7712738081, 1), (22792207253, 1)], hprime := hprime_2272, heq := rfl },
  { C := 125067215, D := 65691648, P := 177248534549, Q := 168727587840, lo := 3671611, hi := 7343219, k := 6037674009605, N0 := 491419496788406555055495203441266252795, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (929641, 1), (848292036821, 1), (40741990409512841, 1)], hprime := hprime_2273, heq := rfl },
  { C := 125067215, D := 65691648, P := 33750443591, Q := 32127943680, lo := 3672289, hi := 7344576, k := 1149439800215, N0 := 17817470438215870280207432193942522985, pe := [(5, 1), (7, 1), (17, 1), (887567, 1), (2693729, 1), (12524893240151634029341, 1)], hprime := hprime_2274, heq := rfl },
  { C := 125067215, D := 65691648, P := 177245124907, Q := 168724342080, lo := 3674107, hi := 7348211, k := 6033456271675, N0 := 491400590493896941754194847136557526725, pe := [(5, 2), (7, 1), (23, 1), (67, 1), (347, 1), (1139147, 1), (4609838822424012197527543, 1)], hprime := hprime_2275, heq := rfl },
  { C := 125067215, D := 65691648, P := 123307924063, Q := 117380088000, lo := 3675162, hi := 7350321, k := 4196219153455, N0 := 237831321442477929312149258291169006545, pe := [(5, 1), (7, 1), (881, 1), (2518635607, 1), (3062384777277621580973261, 1)], hprime := hprime_2276, heq := rfl },
  { C := 125067215, D := 65691648, P := 177238305623, Q := 168717850560, lo := 3679109, hi := 7358216, k := 6025020795815, N0 := 491362778995966440548278750413237687385, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (37243, 1), (546522339719, 1), (638051804248592743, 1)], hprime := hprime_2277, heq := rfl },
  { C := 125067215, D := 65691648, P := 12775369531, Q := 12161213568, lo := 3680795, hi := 7361587, k := 434085733963, N0 := 2552901263553150795625179224362015157, pe := [(7, 1), (17, 1), (19, 1), (23, 2), (31, 1), (1361, 1), (58950980483, 1), (858157361066101, 1)], hprime := hprime_2278, heq := rfl },
  { C := 125067215, D := 65691648, P := 65475568649, Q := 62327932800, lo := 3684259, hi := 7368515, k := 2222658766265, N0 := 67057233742079247223253242669493041735, pe := [(5, 1), (7, 4), (2393, 1), (150636289, 1), (1290802193, 1), (12004704333827, 1)], hprime := hprime_2279, heq := rfl },
  { C := 125067215, D := 65691648, P := 177217847771, Q := 168698376000, lo := 3694201, hi := 7388399, k := 5999714368235, N0 := 491249353230884740104007387332059071765, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (173, 1), (809, 1), (27138283873, 1), (2723184671840236727, 1)], hprime := hprime_2280, heq := rfl },
  { C := 125067215, D := 65691648, P := 172839867443, Q := 164530820160, lo := 37005930, hi := 74011856, k := 584138866115, N0 := 467277445456933853784997204066824897085, pe := [(5, 1), (7, 1), (23, 1), (152388433, 1), (2918644987, 1), (1305105629954787307, 1)], hprime := hprime_2281, heq := rfl },
  { C := 125067215, D := 65691648, P := 123287381587, Q := 117360532800, lo := 3706674, hi := 7413346, k := 4159851738595, N0 := 237752084504602137002241490900726565405, pe := [(5, 1), (7, 1), (2874481, 1), (2363180240235190153852285392943, 1)], hprime := hprime_2282, heq := rfl },
  { C := 125067215, D := 65691648, P := 85197593813, Q := 81101852160, lo := 3718404, hi := 7436805, k := 2865592378565, N0 := 113538129148850816256378268961585912635, pe := [(5, 1), (7, 1), (7507, 1), (74353, 1), (13693978549, 1), (424403673305394359, 1)], hprime := hprime_2283, heq := rfl },
  { C := 125067215, D := 65691648, P := 10320796217, Q := 9824640000, lo := 3733092, hi := 7466180, k := 345770714345, N0 := 1666147633309546159415578193032485655, pe := [(5, 1), (7, 1), (17, 1), (17996232053, 1), (361434924911, 1), (430511557303, 1)], hprime := hprime_2284, heq := rfl },
  { C := 125067215, D := 65691648, P := 177163293499, Q := 168646443840, lo := 3735075, hi := 7470148, k := 5932230561355, N0 := 490946948534538762191447884433309381045, pe := [(5, 1), (7, 1), (23, 1), (87346013, 1), (6982253279920069264449147013, 1)], hprime := hprime_2285, heq := rfl },
  { C := 125067215, D := 65691648, P := 31537543621, Q := 30021425280, lo := 3737678, hi := 7475353, k := 1055284637365, N0 := 15557607221294849313475627757655445835, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (239, 1), (17321, 1), (71540728279, 1), (2250218572858843, 1)], hprime := hprime_2286, heq := rfl },
  { C := 125067215, D := 65691648, P := 693576869, Q := 660234240, lo := 3740728, hi := 7481453, k := 23189005205, N0 := 7524476253748675315863510093913195, pe := [(5, 1), (71, 1), (3664861, 1), (5783495678837075135050669, 1)], hprime := hprime_2287, heq := rfl },
  { C := 125067215, D := 65691648, P := 85190704009, Q := 81095293440, lo := 3741150, hi := 7482297, k := 2847939413305, N0 := 113519766382992502173888223844387601095, pe := [(5, 1), (7, 1), (2713, 1), (221807, 1), (5389871393037802246999619387, 1)], hprime := hprime_2288, heq := rfl },
  { C := 125067215, D := 65691648, P := 43111377697, Q := 41038865280, lo := 3741179, hi := 7482354, k := 1441209459025, N0 := 29071730072538822447540952148691443375, pe := [(5, 3), (7, 1), (19423, 1), (1710592306472522117227202044627, 1)], hprime := hprime_2289, heq := rfl },
  { C := 125067215, D := 65691648, P := 177153064573, Q := 168636706560, lo := 3742843, hi := 7485683, k := 5919577347565, N0 := 490890258019316782601346828557721135635, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (119813, 1), (1186813, 1), (91244025593882057375849, 1)], hprime := hprime_2290, heq := rfl },
  { C := 125067215, D := 65691648, P := 6701472299, Q := 6379309440, lo := 3748442, hi := 7496880, k := 223595536955, N0 := 702469588663575225089056782588501445, pe := [(5, 1), (7, 1), (23, 1), (137, 1), (211, 1), (30187602635892538873928182307, 1)], hprime := hprime_2291, heq := rfl },
  { C := 125067215, D := 65691648, P := 2147822843, Q := 2044569600, lo := 3748462, hi := 7496921, k := 71662009355, N0 := 72157917019380862240729725568582645, pe := [(5, 1), (17, 1), (47, 1), (359, 1), (683, 1), (8287, 1), (8889036985062419228789, 1)], hprime := hprime_2292, heq := rfl },
  { C := 125067215, D := 65691648, P := 177136016363, Q := 168620477760, lo := 3755863, hi := 7511724, k := 5898488657915, N0 := 490795781101204985929075841339058145285, pe := [(5, 1), (7, 1), (23, 1), (97, 1), (24077, 1), (221671, 1), (1177665501412459291310963, 1)], hprime := hprime_2293, heq := rfl },
  { C := 125067215, D := 65691648, P := 123253144127, Q := 117327940800, lo := 3760438, hi := 7520872, k := 4099239380495, N0 := 237620052278507104743588915084300843505, pe := [(5, 1), (7, 1), (49510121, 1), (137126393829950217794048277283, 1)], hprime := hprime_2294, heq := rfl },
  { C := 125067215, D := 65691648, P := 177112148869, Q := 168597757440, lo := 3774249, hi := 7548495, k := 5868964492405, N0 := 490663528691090626141481081638296537995, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (229, 1), (34583, 1), (3973043603, 1), (450503286435114053, 1)], hprime := hprime_2295, heq := rfl },
  { C := 125067215, D := 65691648, P := 123242872889, Q := 117318163200, lo := 3776878, hi := 7553753, k := 4081055673065, N0 := 237580449761579971578846607486486598935, pe := [(5, 1), (7, 1), (4852453, 1), (1398882761014038947069490170297, 1)], hprime := hprime_2296, heq := rfl },
  { C := 125067215, D := 65691648, P := 14882650721, Q := 14167190400, lo := 3780750, hi := 7561496, k := 492318346385, N0 := 3464556530007428160712517196435829615, pe := [(5, 1), (19, 1), (23, 1), (29, 1), (849864771175487, 1), (64335160038878173, 1)], hprime := hprime_2297, heq := rfl },
  { C := 125067215, D := 65691648, P := 172829638517, Q := 164521082880, lo := 37823036, hi := 75646069, k := 571485652325, N0 := 467222138442215677190989091763009682075, pe := [(5, 2), (7, 1), (23, 1), (42487, 1), (2243429, 1), (105019559, 1), (11596286634262679, 1)], hprime := hprime_2298, heq := rfl },
  { C := 125067215, D := 65691648, P := 85176924401, Q := 81082176000, lo := 3787498, hi := 7574994, k := 2812633482785, N0 := 113483045306410583519911659262615157215, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (3278435513690902311712022512281241, 1)], hprime := hprime_2299, heq := rfl },
  { C := 125067215, D := 65691648, P := 123232601651, Q := 117308385600, lo := 3793465, hi := 7586928, k := 4062871965635, N0 := 237540850545068858343113591495032418365, pe := [(5, 1), (7, 1), (787, 1), (6060991, 1), (6658188201629, 1), (213695720252023, 1)], hprime := hprime_2300, heq := rfl },
  { C := 125067215, D := 65691648, P := 177074642807, Q := 168562054080, lo := 3803517, hi := 7607031, k := 5822569375175, N0 := 490455739481124570280138783492606663225, pe := [(5, 2), (7, 1), (23, 1), (121852357635062005038543797141020289, 1)], hprime := hprime_2301, heq := rfl },
  { C := 125067215, D := 65691648, P := 123225754159, Q := 117301867200, lo := 3804607, hi := 7609210, k := 4050749494015, N0 := 237514452900959238368741187282040777985, pe := [(5, 1), (7, 1), (43, 1), (127, 1), (1242652852177566842120706240521311, 1)], hprime := hprime_2302, heq := rfl },
  { C := 125067215, D := 65691648, P := 7792112947, Q := 7417519200, lo := 3815844, hi := 7631686, k := 255392550595, N0 := 949724299689369814035502353876185405, pe := [(5, 1), (7, 1), (13, 1), (1288864406099, 1), (1619492433250670738009, 1)], hprime := hprime_2303, heq := rfl },
  { C := 125067215, D := 65691648, P := 31533971783, Q := 30018024960, lo := 3829493, hi := 7658984, k := 1029866673815, N0 := 15554083314687329172723906493066881385, pe := [(5, 1), (7, 1), (23, 1), (19321842626940781581023486326791157, 1)], hprime := hprime_2304, heq := rfl },
  { C := 125067215, D := 65691648, P := 10021479079, Q := 9539712000, lo := 3834550, hi := 7669097, k := 326859457015, N0 := 1570907885528757406744075995219262985, pe := [(5, 1), (7, 1), (13, 1), (2311, 1), (1493961403444355858264179433497, 1)], hprime := hprime_2305, heq := rfl },
  { C := 125067215, D := 65691648, P := 177033727103, Q := 168523104960, lo := 3835982, hi := 7671962, k := 5771956520015, N0 := 490229110533061150315257698094162443185, pe := [(5, 1), (7, 1), (23, 1), (127873, 1), (4762383470566522891916855763229, 1)], hprime := hprime_2306, heq := rfl },
  { C := 125067215, D := 65691648, P := 123205211683, Q := 117282312000, lo := 3838434, hi := 7676864, k := 4014382079155, N0 := 237435268769739764922982085593359360845, pe := [(5, 1), (7, 1), (1741, 1), (699761, 1), (1974952789, 1), (2819499109836231503, 1)], hprime := hprime_2307, heq := rfl },
  { C := 125067215, D := 65691648, P := 177030317461, Q := 168519859200, lo := 3838714, hi := 7677424, k := 5767738782085, N0 := 490210227151414770344334275397503585915, pe := [(5, 1), (7, 1), (23, 1), (1987, 1), (1476814849, 1), (207521247605668098692981, 1)], hprime := hprime_2308, heq := rfl },
  { C := 125067215, D := 65691648, P := 10317972547, Q := 9821952000, lo := 3840436, hi := 7680870, k := 336014045395, N0 := 1665236061807341563791714643662114605, pe := [(5, 1), (7, 1), (374138827, 1), (127167162991333891286273389, 1)], hprime := hprime_2309, heq := rfl },
  { C := 125067215, D := 65691648, P := 177023498177, Q := 168513367680, lo := 3844188, hi := 7688373, k := 5759303306225, N0 := 490172461479210735799172045890283484175, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (313, 1), (3671, 1), (33587, 1), (68976507007, 1), (2691119407213, 1)], hprime := hprime_2310, heq := rfl },
  { C := 125067215, D := 65691648, P := 123191516699, Q := 117269275200, lo := 3861327, hi := 7722652, k := 3990137135915, N0 := 237382486683184604690274443592816336085, pe := [(5, 1), (7, 1), (733, 1), (1087, 1), (224764574893, 1), (37872087907934234177, 1)], hprime := hprime_2311, heq := rfl },
  { C := 125067215, D := 65691648, P := 50347131661, Q := 47926771200, lo := 3870619, hi := 7741235, k := 1626814281085, N0 := 39649392445829037541123731668650166915, pe := [(5, 1), (7, 1), (349, 1), (653, 1), (9127, 1), (544630343363513425950079151, 1)], hprime := hprime_2312, heq := rfl },
  { C := 125067215, D := 65691648, P := 176982582473, Q := 168474418560, lo := 3877374, hi := 7754745, k := 5708690451065, N0 := 489945897996470839635367913657696032135, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (678299, 1), (1469407, 1), (14893785938874617574439, 1)], hprime := hprime_2313, heq := rfl },
  { C := 125067215, D := 65691648, P := 14619189149, Q := 13916394240, lo := 3879749, hi := 7759495, k := 471262965005, N0 := 3342978938997905165915725899464561395, pe := [(5, 1), (7, 1), (2141, 1), (2203961, 1), (2257892779, 1), (8964822786327143, 1)], hprime := hprime_2314, heq := rfl },
  { C := 125067215, D := 65691648, P := 176979172831, Q := 168471172800, lo := 3880166, hi := 7760329, k := 5704472713135, N0 := 489927020070268086647867570391525238865, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (180667, 1), (11438873, 1), (10154895119761460765387, 1)], hprime := hprime_2315, heq := rfl },
  { C := 125067215, D := 65691648, P := 176962124621, Q := 168454944000, lo := 3894188, hi := 7788374, k := 5683384023485, N0 := 489832635894697948693788933491159336515, pe := [(5, 1), (7, 1), (23, 1), (46215428669, 1), (13166333494623566445197267, 1)], hprime := hprime_2316, heq := rfl },
  { C := 125067215, D := 65691648, P := 85145920283, Q := 81052661760, lo := 3896161, hi := 7792318, k := 2733195139115, N0 := 113400444602882975414606576510170032085, pe := [(5, 1), (7, 2), (37, 1), (2843, 1), (432037, 1), (10184721257162862226097899, 1)], hprime := hprime_2317, heq := rfl },
  { C := 125067215, D := 65691648, P := 6700498177, Q := 6378382080, lo := 3903040, hi := 7806077, k := 214707768625, N0 := 702265374968054207281660349790253775, pe := [(5, 2), (7, 1), (19, 1), (23, 1), (41, 1), (827, 1), (4231589462533, 1), (64001312046019, 1)], hprime := hprime_2318, heq := rfl },
  { C := 125067215, D := 65691648, P := 123164126731, Q := 117243201600, lo := 3907960, hi := 7815917, k := 3941647249435, N0 := 237276940112293057179575381492317294565, pe := [(5, 1), (7, 1), (29, 1), (47, 1), (23321321, 1), (64242677911, 1), (3319822395154403, 1)], hprime := hprime_2319, heq := rfl },
  { C := 125067215, D := 65691648, P := 176938257127, Q := 168432223680, lo := 3913996, hi := 7827989, k := 5653859857975, N0 := 489700513324141911111663464236013652425, pe := [(5, 2), (7, 1), (23, 1), (577, 1), (686201, 1), (307282278727307399368629401, 1)], hprime := hprime_2320, heq := rfl },
  { C := 125067215, D := 65691648, P := 85139030479, Q := 81046103040, lo := 3921171, hi := 7842339, k := 2715542173855, N0 := 113382092974861435109625345524532168545, pe := [(5, 1), (7, 1), (4451, 1), (6257, 1), (730745702909, 1), (159179232277921949, 1)], hprime := hprime_2321, heq := rfl },
  { C := 125067215, D := 65691648, P := 123153855493, Q := 117233424000, lo := 3925745, hi := 7851486, k := 3923463542005, N0 := 237237366198971430066246934482956937995, pe := [(5, 1), (7, 1), (743, 1), (9122759707708957126177540260832799, 1)], hprime := hprime_2322, heq := rfl },
  { C := 125067215, D := 65691648, P := 12585469921, Q := 11980442880, lo := 3928903, hi := 7857804, k := 400628392465, N0 := 2477570040466543357383855966918794735, pe := [(5, 1), (7, 1), (2124589, 1), (33318310243487676337586180089, 1)], hprime := hprime_2323, heq := rfl },
  { C := 125067215, D := 65691648, P := 12769573303, Q := 12155695776, lo := 3928993, hi := 7857983, k := 406479596551, N0 := 2550585225556060885786255648314725369, pe := [(7, 1), (17, 1), (23, 1), (16158535271, 1), (57671739615221287469647, 1)], hprime := hprime_2324, heq := rfl },
  { C := 125067215, D := 65691648, P := 7790736431, Q := 7416208800, lo := 3932955, hi := 7865908, k := 247743995135, N0 := 949388774756518960016034101115396865, pe := [(5, 1), (7, 1), (13, 1), (107, 1), (131, 1), (4127171, 1), (36068257305650805298429, 1)], hprime := hprime_2325, heq := rfl },
  { C := 125067215, D := 65691648, P := 176907570349, Q := 168403011840, lo := 3939768, hi := 7879534, k := 5615900216605, N0 := 489530667633842129455075785031454765795, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (89, 1), (2897, 1), (7980617, 1), (9689969167, 1), (1794063193961, 1)], hprime := hprime_2326, heq := rfl },
  { C := 125067215, D := 65691648, P := 50340143129, Q := 47920118400, lo := 3944167, hi := 7888331, k := 1596256830665, N0 := 39638385795998748110298056819150273335, pe := [(5, 1), (7, 1), (233, 1), (11555248147, 1), (420642082248033573120631, 1)], hprime := hprime_2327, heq := rfl },
  { C := 125067215, D := 65691648, P := 14878823699, Q := 14163547200, lo := 3945181, hi := 7890359, k := 471677642915, N0 := 3462774923541233867237481278653749085, pe := [(5, 1), (23, 1), (30111086291662903193369402423076079, 1)], hprime := hprime_2328, heq := rfl },
  { C := 125067215, D := 65691648, P := 123140160509, Q := 117220387200, lo := 3949715, hi := 7899427, k := 3899218598765, N0 := 237184606115189736026934569858147673235, pe := [(5, 1), (7, 1), (47, 1), (31333, 1), (4601703344419393248287506580371, 1)], hprime := hprime_2329, heq := rfl },
  { C := 125067215, D := 65691648, P := 10314584143, Q := 9818726400, lo := 3977776, hi := 7955549, k := 324306042655, N0 := 1664142505258470907798937108446085345, pe := [(5, 1), (7, 1), (101, 1), (1519691, 1), (309774599251815055118154637, 1)], hprime := hprime_2330, heq := rfl },
  { C := 125067215, D := 65691648, P := 172805771023, Q := 164498362560, lo := 39877995, hi := 79755987, k := 541961486815, N0 := 467093101470575061432957348391912996385, pe := [(5, 1), (7, 1), (23, 1), (89, 1), (16932389, 1), (289598527, 1), (1329544814005878671, 1)], hprime := hprime_2331, heq := rfl },
  { C := 125067215, D := 65691648, P := 43093800587, Q := 41022132480, lo := 3989389, hi := 7978776, k := 1350989598875, N0 := 29048028522387858711921288812162887525, pe := [(5, 2), (7, 1), (293, 1), (2273, 1), (28933, 1), (2376247, 1), (3625154404155958837, 1)], hprime := hprime_2332, heq := rfl },
  { C := 125067215, D := 65691648, P := 7790048173, Q := 7415553600, lo := 3994265, hi := 7988527, k := 243919717405, N0 := 949221034519611400380299188638874595, pe := [(5, 1), (7, 1), (13, 1), (331, 1), (7331, 1), (690397141969, 1), (1245276403208501, 1)], hprime := hprime_2333, heq := rfl },
  { C := 125067215, D := 65691648, P := 85118361067, Q := 81026426880, lo := 3998192, hi := 7996382, k := 2662583278075, N0 := 113327047001066233216688703872866936325, pe := [(5, 2), (7, 1), (1424132710894609, 1), (454721052867032967131, 1)], hprime := hprime_2334, heq := rfl },
  { C := 125067215, D := 65691648, P := 123112770541, Q := 117194313600, lo := 3998562, hi := 7997121, k := 3850728712285, N0 := 237079103549845120903026062509116151715, pe := [(5, 1), (7, 1), (13, 1), (7440893, 1), (70025597039874708794376189161, 1)], hprime := hprime_2335, heq := rfl },
  { C := 125067215, D := 65691648, P := 10314019409, Q := 9818188800, lo := 4001636, hi := 8003269, k := 322354708865, N0 := 1663960280754514041062125868761579135, pe := [(5, 1), (7, 1), (47541722307271829744632167678902261, 1)], hprime := hprime_2336, heq := rfl },
  { C := 125067215, D := 65691648, P := 176829148583, Q := 168328359360, lo := 4007242, hi := 8014481, k := 5518892244215, N0 := 489096751376626336103775709092222558985, pe := [(5, 1), (7, 1), (23, 1), (24877935158052491, 1), (24422187787474292447, 1)], hprime := hprime_2337, heq := rfl },
  { C := 125067215, D := 65691648, P := 123099075557, Q := 117181276800, lo := 4023450, hi := 8046896, k := 3826483769045, N0 := 237026361068282199818429919784893894955, pe := [(5, 1), (7, 1), (510000473, 1), (13278775419504489071238842881, 1)], hprime := hprime_2338, heq := rfl },
  { C := 125067215, D := 65691648, P := 11588835443, Q := 11031720000, lo := 4023833, hi := 8047663, k := 360199818755, N0 := 2100712686748288613892268271454581245, pe := [(5, 1), (7, 1), (23, 1), (12413, 1), (2293141, 1), (1632094241, 1), (56171759900953, 1)], hprime := hprime_2339, heq := rfl },
  { C := 125067215, D := 65691648, P := 176795052163, Q := 168295901760, lo := 4037324, hi := 8074645, k := 5476714864915, N0 := 488908152144238496681733897636620738285, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (293, 1), (2542201, 1), (53770907261, 1), (798091945181051, 1)], hprime := hprime_2340, heq := rfl },
  { C := 125067215, D := 65691648, P := 85108026361, Q := 81016588800, lo := 4037864, hi := 8075724, k := 2636103830185, N0 := 113299529026195180470099349406236521815, pe := [(5, 1), (7, 1), (667088771, 1), (4852621632194186233299862079, 1)], hprime := hprime_2341, heq := rfl },
  { C := 125067215, D := 65691648, P := 22510461773, Q := 21428305920, lo := 4038314, hi := 8076624, k := 697152840125, N0 := 7926032957419923254713183840547102275, pe := [(5, 2), (7, 1), (1693, 1), (572293949921, 1), (46745704817255831921, 1)], hprime := hprime_2342, heq := rfl },
  { C := 125067215, D := 65691648, P := 65416645663, Q := 62271840960, lo := 4039042, hi := 8078081, k := 2025599365615, N0 := 66936593726945574477573474815639981585, pe := [(5, 1), (7, 1), (91992777937, 1), (20789394008667627075397963, 1)], hprime := hprime_2343, heq := rfl },
  { C := 125067215, D := 65691648, P := 176788232879, Q := 168289410240, lo := 4043396, hi := 8086789, k := 5468279389055, N0 := 488870436662115830384063998889890825345, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (1283, 1), (7064744103759256857621103761989, 1)], hprime := hprime_2344, heq := rfl },
  { C := 125067215, D := 65691648, P := 10229874043, Q := 9738086400, lo := 40480382, hi := 80960761, k := 31605974155, N0 := 1636920326965972612329409974483753845, pe := [(5, 1), (7, 1), (151, 1), (138610554186919, 1), (2234530311047579143, 1)], hprime := hprime_2345, heq := rfl },
  { C := 125067215, D := 65691648, P := 10312889941, Q := 9817113600, lo := 4050233, hi := 8100463, k := 318452041285, N0 := 1663595861678761658384490546122422715, pe := [(5, 1), (7, 1), (3593797408800691, 1), (13225929268378230739, 1)], hprime := hprime_2346, heq := rfl },
  { C := 125067215, D := 65691648, P := 172798951739, Q := 164491871040, lo := 40506899, hi := 81013796, k := 533526010955, N0 := 467056237037658204549287840801321067445, pe := [(5, 1), (7, 1), (23, 1), (293, 1), (2551, 1), (4507, 1), (172229546717715594348395249, 1)], hprime := hprime_2347, heq := rfl },
  { C := 125067215, D := 65691648, P := 85104581459, Q := 81013309440, lo := 4051265, hi := 8102527, k := 2627277347555, N0 := 113290357110427281139736818859463746845, pe := [(5, 1), (7, 1), (15241, 1), (1755867216182179, 1), (120953869911288653, 1)], hprime := hprime_2348, heq := rfl },
  { C := 125067215, D := 65691648, P := 123081956827, Q := 117164980800, lo := 4055006, hi := 8110009, k := 3796177589995, N0 := 236960441217368598285207970395516234005, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (21822139, 1), (228628643741433155960174041, 1)], hprime := hprime_2349, heq := rfl },
  { C := 125067215, D := 65691648, P := 2263727629, Q := 2154902400, lo := 4056558, hi := 8113112, k := 69792727165, N0 := 80155884013487549842994491493416835, pe := [(5, 1), (7, 1), (7151, 1), (255234533, 1), (1254761405780146448707, 1)], hprime := hprime_2350, heq := rfl },
  { C := 125067215, D := 65691648, P := 50329660331, Q := 47910139200, lo := 4059926, hi := 8119849, k := 1550420655035, N0 := 39621878686125990122616215407195472965, pe := [(5, 1), (7, 1), (4723, 1), (801833, 1), (6543533, 1), (45682814319541725017, 1)], hprime := hprime_2351, heq := rfl },
  { C := 125067215, D := 65691648, P := 176767775027, Q := 168269935680, lo := 4061725, hi := 8123448, k := 5442972961475, N0 := 488757298944457634664531229738481988925, pe := [(5, 2), (7, 1), (23, 1), (28672057190449, 1), (4235147273331020108213, 1)], hprime := hprime_2352, heq := rfl },
  { C := 125067215, D := 65691648, P := 12766675189, Q := 12152936880, lo := 4066179, hi := 8132355, k := 392676527845, N0 := 2549427600702206746961878483765276955, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (8861, 1), (84629, 1), (2075539, 1), (14798111, 1), (8088328043, 1)], hprime := hprime_2353, heq := rfl },
  { C := 125067215, D := 65691648, P := 176757546101, Q := 168260198400, lo := 4070954, hi := 8141905, k := 5430319747685, N0 := 488700734995527801089845616650216828315, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (12916631029351864704370176203256689, 1)], hprime := hprime_2354, heq := rfl },
  { C := 125067215, D := 65691648, P := 18172847093, Q := 17299215360, lo := 4075592, hi := 8151181, k := 557668270565, N0 := 5165745541952810233897339799853956635, pe := [(5, 1), (7, 1), (253367, 1), (646253, 1), (585714601, 1), (1538956319695811, 1)], hprime := hprime_2355, heq := rfl },
  { C := 125067215, D := 65691648, P := 121147540337, Q := 115323532800, lo := 40776178, hi := 81552353, k := 371579357345, N0 := 229570548007421521555703346521318946655, pe := [(5, 1), (7, 1), (5229061, 1), (1254366417698657131506857795153, 1)], hprime := hprime_2356, heq := rfl },
  { C := 125067215, D := 65691648, P := 176737088249, Q := 168240723840, lo := 4089541, hi := 8179079, k := 5405013320105, N0 := 488587616917466662510635933448565022295, pe := [(5, 1), (7, 1), (23, 1), (2239, 1), (271076882102683741638561987493621, 1)], hprime := hprime_2357, heq := rfl },
  { C := 125067215, D := 65691648, P := 123061414351, Q := 117145425600, lo := 4093545, hi := 8187088, k := 3759810175135, N0 := 236881349497797682851709033684916608865, pe := [(5, 1), (7, 1), (31, 1), (149, 1), (141199547490139, 1), (10377232736475211379, 1)], hprime := hprime_2358, heq := rfl },
  { C := 125067215, D := 65691648, P := 14799731911, Q := 14088254400, lo := 41038446, hi := 82076889, k := 45103104535, N0 := 3426057643056122988820336566454271465, pe := [(5, 1), (23, 1), (12511, 1), (596693, 1), (1421401, 1), (2750903, 1), (1020615041639, 1)], hprime := hprime_2359, heq := rfl },
  { C := 125067215, D := 65691648, P := 176716630397, Q := 168221249280, lo := 4108303, hi := 8216603, k := 5379706892525, N0 := 488474511932470228691641640880084569875, pe := [(5, 3), (7, 1), (23, 1), (59, 1), (311, 1), (16008541, 1), (82630782467107502669191, 1)], hprime := hprime_2360, heq := rfl },
  { C := 125067215, D := 65691648, P := 123051143113, Q := 117135648000, lo := 4113096, hi := 8226189, k := 3741626467705, N0 := 236841808588636255028473502739156892295, pe := [(5, 1), (7, 1), (113, 1), (13831, 1), (1572731, 1), (2752985046565057163308609, 1)], hprime := hprime_2361, heq := rfl },
  { C := 125067215, D := 65691648, P := 176706401471, Q := 168211512000, lo := 4117750, hi := 8235497, k := 5367053678735, N0 := 488417964349871276067225266083283601265, pe := [(5, 1), (7, 1), (23, 1), (421, 1), (57241, 1), (25177142660551414649729529793, 1)], hprime := hprime_2362, heq := rfl },
  { C := 125067215, D := 65691648, P := 123047719367, Q := 117132388800, lo := 4119655, hi := 8239308, k := 3735565231895, N0 := 236828629019008227960508168336428112105, pe := [(5, 1), (7, 1), (540367, 1), (12522104898496668690538529149709, 1)], hprime := hprime_2363, heq := rfl },
  { C := 125067215, D := 65691648, P := 14874996677, Q := 14159904000, lo := 4124662, hi := 8249322, k := 451036939445, N0 := 3460993775277692745316094183848180555, pe := [(5, 1), (23, 1), (19051, 1), (1579738493826727226605059729307, 1)], hprime := hprime_2364, heq := rfl },
  { C := 125067215, D := 65691648, P := 176692762903, Q := 168198528960, lo := 4130416, hi := 8260829, k := 5350182727015, N0 := 488342572664820057752531640489337836185, pe := [(5, 1), (7, 1), (23, 1), (1129, 1), (1249, 1), (35831, 1), (12006416287165456144962667, 1)], hprime := hprime_2365, heq := rfl },
  { C := 125067215, D := 65691648, P := 28756527479, Q := 27374101440, lo := 4146510, hi := 8293016, k := 867356045255, N0 := 12934806772872729077958985690487001145, pe := [(5, 1), (7, 1), (211, 1), (3907, 1), (448297208432990837858995708811, 1)], hprime := hprime_2366, heq := rfl },
  { C := 125067215, D := 65691648, P := 3662300113, Q := 3486240640, lo := 4152421, hi := 8304839, k := 110305254145, N0 := 209794898531988147496605411814630655, pe := [(5, 1), (23, 1), (37, 1), (59, 1), (23269, 1), (1175670427, 1), (30547806698191093, 1)], hprime := hprime_2367, heq := rfl },
  { C := 125067215, D := 65691648, P := 123027176891, Q := 117112833600, lo := 4159462, hi := 8318921, k := 3699197817035, N0 := 236749559302210778720404509001562246965, pe := [(5, 1), (7, 1), (31, 1), (491, 1), (3202644339893, 1), (138761580198480672383, 1)], hprime := hprime_2368, heq := rfl },
  { C := 125067215, D := 65691648, P := 85077022243, Q := 80987074560, lo := 4161808, hi := 8323612, k := 2556665486515, N0 := 113216995149688215029847151443154084685, pe := [(5, 1), (7, 1), (3433, 1), (942257876490268528399543518315127, 1)], hprime := hprime_2369, heq := rfl },
  { C := 125067215, D := 65691648, P := 84177902821, Q := 80131161600, lo := 41619884, hi := 83239766, k := 252953520085, N0 := 110836594120277018946635608031509583915, pe := [(5, 1), (7, 1), (599, 1), (5286744293836251798074677225447631, 1)], hprime := hprime_2370, heq := rfl },
  { C := 125067215, D := 65691648, P := 176651847199, Q := 168159579840, lo := 4168897, hi := 8337792, k := 5299569871855, N0 := 488116432524505615502358472062624150545, pe := [(5, 1), (7, 1), (23, 2), (198977, 1), (132494189693462078923202977739, 1)], hprime := hprime_2371, heq := rfl },
  { C := 125067215, D := 65691648, P := 85073577341, Q := 80983795200, lo := 4176056, hi := 8352110, k := 2547839003885, N0 := 113207826575271347832737265135849444115, pe := [(5, 1), (7, 2), (571, 1), (3709, 1), (1023101, 1), (213254850276501905363293, 1)], hprime := hprime_2372, heq := rfl },
  { C := 125067215, D := 65691648, P := 176641618273, Q := 168149842560, lo := 4178633, hi := 8357263, k := 5286916658065, N0 := 488059905672592445414949799101677825135, pe := [(5, 1), (7, 1), (23, 1), (2267, 1), (44789, 1), (81559, 1), (65571959, 1), (1116514362740869, 1)], hprime := hprime_2373, heq := rfl },
  { C := 125067215, D := 65691648, P := 123016905653, Q := 117103056000, lo := 4179660, hi := 8359317, k := 3681014109605, N0 := 236710029394436083993866616743669410395, pe := [(5, 1), (7, 1), (5351, 1), (1263902765274507216241912682508847, 1)], hprime := hprime_2374, heq := rfl },
  { C := 125067215, D := 65691648, P := 43079738899, Q := 41008746240, lo := 4213174, hi := 8426345, k := 1278813710755, N0 := 29029074241513507678929767166722135645, pe := [(5, 1), (7, 2), (5381, 1), (22019330479892219167918691364341, 1)], hprime := hprime_2375, heq := rfl },
  { C := 125067215, D := 65691648, P := 10223941999, Q := 9732441600, lo := 4214517, hi := 8429031, k := 303399050815, N0 := 1635022807945990533138234748862325185, pe := [(5, 1), (7, 1), (3049, 1), (1208914787220337, 1), (12673677647715907, 1)], hprime := hprime_2376, heq := rfl },
  { C := 125067215, D := 65691648, P := 176604112211, Q := 168114139200, lo := 4214732, hi := 8429460, k := 5240521540835, N0 := 487852668553521440276023139321380027165, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (89, 1), (653, 1), (2887, 1), (1631911, 1), (33034790750110142311, 1)], hprime := hprime_2377, heq := rfl },
  { C := 125067215, D := 65691648, P := 122996363177, Q := 117083500800, lo := 4220661, hi := 8441319, k := 3644646694745, N0 := 236630979480134754327818707046963929255, pe := [(5, 1), (7, 1), (317, 1), (1357385261, 1), (15712350760195544569962389, 1)], hprime := hprime_2378, heq := rfl },
  { C := 125067215, D := 65691648, P := 176590473643, Q := 168101156160, lo := 4228018, hi := 8456032, k := 5223650589115, N0 := 487777320512019237828714149171338774085, pe := [(5, 1), (7, 1), (23, 1), (605934559642259922768589005181787297, 1)], hprime := hprime_2379, heq := rfl },
  { C := 125067215, D := 65691648, P := 176580244717, Q := 168091418880, lo := 4238038, hi := 8476074, k := 5210997375325, N0 := 487720813299703124881628562160149479075, pe := [(5, 2), (7, 1), (23, 1), (53, 1), (547, 1), (35279, 1), (42417181057, 1), (2793084915659371, 1)], hprime := hprime_2380, heq := rfl },
  { C := 125067215, D := 65691648, P := 122986091939, Q := 117073723200, lo := 4241470, hi := 8482937, k := 3626462987315, N0 := 236591459473608119388308689608151284685, pe := [(5, 1), (7, 1), (17, 2), (6226201, 1), (24829433254753, 1), (151301499670823, 1)], hprime := hprime_2381, heq := rfl },
  { C := 125067215, D := 65691648, P := 176573425433, Q := 168084927360, lo := 4244746, hi := 8489489, k := 5202561899465, N0 := 487683143643306925244712530629519303735, pe := [(5, 1), (7, 1), (23, 2), (20445287, 1), (8808836688749, 1), (146252149812023, 1)], hprime := hprime_2382, heq := rfl },
  { C := 125067215, D := 65691648, P := 172778493887, Q := 164472396480, lo := 42518877, hi := 85037750, k := 508219583375, N0 := 466945652467617437071756245118326183025, pe := [(5, 2), (7, 1), (19, 1), (23, 1), (97, 1), (442679687, 1), (142195391762273825647621, 1)], hprime := hprime_2383, heq := rfl },
  { C := 125067215, D := 65691648, P := 176563196507, Q := 168075190080, lo := 4254848, hi := 8509694, k := 5189908685675, N0 := 487626641886434439281050023048818072725, pe := [(5, 2), (7, 1), (23, 1), (41, 1), (563, 1), (23221063, 1), (226020167599628895750161, 1)], hprime := hprime_2384, heq := rfl },
  { C := 125067215, D := 65691648, P := 122975820701, Q := 117063945600, lo := 4262488, hi := 8524974, k := 3608279279885, N0 := 236551942767497504377807963775698704115, pe := [(5, 1), (7, 1), (1109, 1), (11359459, 1), (536499449070042602394035119, 1)], hprime := hprime_2385, heq := rfl },
  { C := 125067215, D := 65691648, P := 12762811037, Q := 12149258352, lo := 4264834, hi := 8529665, k := 374272436237, N0 := 2547884509639710222998352244265179123, pe := [(7, 1), (17, 2), (23, 1), (41, 1), (1335586937723973993139527587707, 1)], hprime := hprime_2386, heq := rfl },
  { C := 125067215, D := 65691648, P := 176552967581, Q := 168065452800, lo := 4265000, hi := 8529997, k := 5177255471885, N0 := 487570143402828129507441363126409680115, pe := [(5, 1), (7, 1), (23, 1), (11704387, 1), (9277376009471, 1), (5577857195795459, 1)], hprime := hprime_2387, heq := rfl },
  { C := 125067215, D := 65691648, P := 27948957121, Q := 26605353600, lo := 4273563, hi := 8547124, k := 817935577585, N0 := 12218510729977213681416962818919206415, pe := [(5, 1), (7, 1), (17, 1), (6043, 1), (10922963008747, 1), (311105903060137517, 1)], hprime := hprime_2388, heq := rfl },
  { C := 125067215, D := 65691648, P := 176539329013, Q := 168052469760, lo := 4278613, hi := 8557224, k := 5160384520165, N0 := 487494817183100434993824690698320683035, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (1277, 1), (18637, 1), (480099606927825861631833371, 1)], hprime := hprime_2389, heq := rfl },
  { C := 125067215, D := 65691648, P := 8629428383, Q := 8214581760, lo := 4283003, hi := 8566003, k := 251986517615, N0 := 1164799343461912050860087056412893585, pe := [(5, 1), (7, 1), (38481160477, 1), (864838295655355730213303, 1)], hprime := hprime_2390, heq := rfl },
  { C := 125067215, D := 65691648, P := 33725539453, Q := 32104235520, lo := 4284723, hi := 8569443, k := 984418540525, N0 := 17791184756048066505850286993137017875, pe := [(5, 3), (7, 1), (1237, 1), (31513, 1), (180172178353, 1), (2895007133779693, 1)], hprime := hprime_2391, heq := rfl },
  { C := 125067215, D := 65691648, P := 176532509729, Q := 168045978240, lo := 4285453, hi := 8570904, k := 5151949044305, N0 := 487457156255414038530385586256471410095, pe := [(5, 1), (7, 1), (23, 1), (1831, 1), (330713730239670843770933024587909, 1)], hprime := hprime_2392, heq := rfl },
  { C := 125067215, D := 65691648, P := 84174457919, Q := 80127882240, lo := 43122898, hi := 86245793, k := 244127037455, N0 := 110827522445040083613852404668780840945, pe := [(5, 1), (7, 1), (19, 1), (1026639726667241, 1), (162333410796210094513, 1)], hprime := hprime_2393, heq := rfl },
  { C := 125067215, D := 65691648, P := 122948430733, Q := 117037872000, lo := 4319588, hi := 8639173, k := 3559789393405, N0 := 236446581019903072891629231631363246595, pe := [(5, 1), (7, 1), (19, 1), (912672991, 1), (389579588699565301915119973, 1)], hprime := hprime_2394, heq := rfl },
  { C := 125067215, D := 65691648, P := 176498413309, Q := 168013520640, lo := 4319992, hi := 8639981, k := 5109771665005, N0 := 487268873438756564146882381769177301395, pe := [(5, 1), (7, 1), (23, 1), (199, 1), (1004350226813, 1), (3028548485821384472197, 1)], hprime := hprime_2395, heq := rfl },
  { C := 125067215, D := 65691648, P := 85035683419, Q := 80947722240, lo := 4339565, hi := 8679128, k := 2450747694955, N0 := 113106996759926710975047906844931383445, pe := [(5, 1), (7, 1), (17, 1), (190095792873826405000080515705767031, 1)], hprime := hprime_2396, heq := rfl },
  { C := 125067215, D := 65691648, P := 176467726531, Q := 167984308800, lo := 4351568, hi := 8703133, k := 5071812023635, N0 := 487099449999793511007241050484394568365, pe := [(5, 1), (7, 1), (23, 1), (65357, 1), (9258265900696072056175386279949, 1)], hprime := hprime_2397, heq := rfl },
  { C := 125067215, D := 65691648, P := 85032238517, Q := 80944442880, lo := 4355075, hi := 8710146, k := 2441921212325, N0 := 113097832640644553288941546190250922075, pe := [(5, 2), (7, 1), (73523, 1), (237049714667, 1), (37081182684209160709, 1)], hprime := hprime_2398, heq := rfl },
  { C := 125067215, D := 65691648, P := 50305200469, Q := 47886854400, lo := 4358619, hi := 8717234, k := 1443469578565, N0 := 39583375465828710224623049470011125435, pe := [(5, 1), (7, 1), (47, 1), (679342541, 1), (993379603379, 1), (35656841756177, 1)], hprime := hprime_2399, heq := rfl }]
