Desk note - t34 (2026-12-21 12:12) - El-Mallakh / unsloth-studio

SUMMARY
1) Overnight recovery: Studio restart killed the two background compile jobs
   (bigcert t29 + gated certdiv runner) around midnight; RESULTS never written.
   Both restarted: bigcert bg-6wguenqf (timeout 6h), certdiv gate bg-xjqvjy7v.
2) Queue item 3 CLOSED with a negative result: computed per-entry cost predictors
   for all 14,243 table entries (enumeration size prod(e_i+1), N0 bits, and the
   in-window divisor count = #d with (d+2DQ)%k==0 and lo<=(d+2DQ)/k<=hi).
   inwin = 0 for EVERY entry => the decide(Nat.Prime x) branch of cascadeBool is
   never forced anywhere (consistent with the t385 precheck "0 AP survivors").
   Entry 399 (96 divisors, 127-bit N0) is median-class; the 22 entries with
   4,096-8,192 divisors kernel-compiled in the same 35-76s chunks. So there is
   NO data-identifiable slow-entry class: the probe399 150s timeout was an
   artifact of #eval gapCheckDiv over the fail-closed full-table scan, not
   intrinsic per-entry VM cost.
3) Built the cert-reuse map the 48-kit needs (t34_cert_map.json): idx ->
   {chunk, theorem t385_gc_<idx>, key, enum, N0bits} for all 14,243 kernel
   certs (all 36 chunks RC=0). Chunk layout verified exact: chunk = idx//400,
   last chunk 243 nodes; grep-verified every theorem present; spot-checks 0 miss.
   Harness rule recorded in the file: import the chunk, use the theorem, NEVER
   VM-eval gapCheckDiv per entry.

HONEST ASSESSMENT
- Item 3's original framing ("identify slow entries, precompute their certs")
  dissolved: certs for all 14,243 already exist and no slow class exists. The
  residual is a cheap confirmation probe (#eval! single entry bypassing the
  table scan) - queued, not blocking.
- bigcert is the only live critical path; at yesterday's pre-death rate
  (3.26 GB plateau, ~2h no output on one native_decide) the 6h timeout may bind.
  If it times out again, plan B = split the two skeleton theorems into separate
  files/timeout budgets so skeleton 1 (136k nodes) lands independently.

NEXT QUEUE
1) bigcert RC=0 -> gated runner assembles 48-kit -> H3 closure statement.
2) Concrete gapCheckDiv cert instances for the 48 skeletons' clamped windows,
   consuming t34_cert_map.json (import only covering chunks).
3) Confirm probe399 artifact diagnosis with a single-entry #eval! probe.
4) PR #316291 merge (external blocker).
