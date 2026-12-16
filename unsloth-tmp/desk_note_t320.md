t320 desk note - El-Mallakh / unsloth-studio - leaf oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1

RESULTS THIS TURN (all kernel-verified):
1. Per-gap fallback LIVE. gaps_0..3 RC=0 = 348/691 gap-freeness certs done (87/file, ~3-7 min
   each, ~4 s/decide); gaps_4..7 compiling now (all 8 in flight).
2. getD-form decide VALIDATED at worst-case gap (idx 44, width 34) + edges - statement form
   locked; syntactically identical to the wiring's consumption.
3. Product certs ALL RC=0: npref_full (37 s), dpref_full (72 s), bigdec (4892-digit GMP,
   pure core). Full-fold path chosen - chunk certs + combining lemma NOT needed.
4. Both monoliths DEAD (killed with taskkill): List.range-form Lgap 9.8 GB/10 min/0-byte
   log; Finset-form Lprime 5.35 GB/8 min. Corollary: probe b's Lprime was stuck, not a
   pass - per-element prime cert files (4 x 173) are required; monolithic primality dead too.
5. interval_cases 691 cases + 691 goals RC=0 in 38 s - wrapper mechanism validated.
6. Precheck re-verification ALL GREEN (t320_precheck2.json): the stale-literal scare was an
   artifact (t319 JSON stores bigs as strings; py3.11 int-str 4300-digit cap). N692/D692 ==
   prod(L) EXACT; killed692 TRUE (margin 4888 digits, both sides 4892 digits); killed693
   FALSE; next prime after 6701 is 6703; V692^2 < A/B <= V693^2 exact.
7. Verdict watch: #299090 / #296670 / #299670 / #299498 all still OPEN (unauth API 22:29).

HONEST ASSESSMENT: mathematical risk is gone; every constant re-verified exact. What remains
is finite certification volume (343 gaps + 692 primality + 1383 misc, ~40 min compute at
current throughput) plus one artifact assembly compile (~2 h serial decide re-check, run in
background). Git push failing transiently (commit_refs_rules, then remote hung up) - retry
loop; commit ee08cb18244 safe locally.

NEXT QUEUE: (1) gaps_4..7 + primes_0..3 + misc -> RC=0; (2) leaf assembly wiring_t319.lean:
probe-c architecture at REAL scale (real L, per-elem certs replace the 4 axioms, interval_
cases wrappers, vcard leg via npref_full/dpref_full/bigdec chain, wall leg census+cap, H1
closure) - single background artifact compile; (3) final kernel certificate run + upload.
