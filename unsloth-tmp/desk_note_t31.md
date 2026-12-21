a215486 t31 (El-Mallakh/unsloth-studio): master reduction proof UPLOADED + chain restart, facP fully green, new wall diagnosed.

ARTIFACT: REDUCTION-master_a215486_t31.md (147L, commit 6f859f5576a) - end-to-end reduction
from the node claim (Lehmer totient restricted to 4 <= omega(n)) through @givanse R1.H2.R1,
our t1 kernel-accepted reduction (PR #316291), down to H1/H2/H3. Structural headline: the
node closes IFF H3 closes - H2's band is vacuous (Burcsi-Czirbusz-Farkas 2011), H1
(4<=omega<=13) is what the kit constructively proves. Residual obligations (a)-(f) with
owners; only external blocker = PR #316291 merge (open since 12-18).

COMPUTE STATE:
- 9h idle diagnosed: all 3 bg jobs died ~11:01 with zero RESULTS (session-scoped death,
  banked lesson again). Files verified healthy; all 3 relaunched as durable bg tasks.
- bigcert (two clamped ceiling skeletons elimDiv_s1/s2): lean alive at 3.2 GB plateau -
  memory clamp holding as designed (unclamped = 70+ GB).
- chain t31b: stage B' chunk 30 rerun solo (-P 1) RC=0 in 1555s -> facP 32/32 RC=0 GREEN.
  Stage C (36 facTablePart tables): 0/36, identical error - max recursion depth at the
  400-entry List def site (each entry carries heq := rfl over up-to-36-digit N0 literals).
  NOT a memory wall; known error class. Fix probe live: part 00 + maxRecDepth 400000 +
  maxHeartbeats 1600000; fallback if it dies = regenerate as 200-entry chunks / extract
  per-entry rfl theorems out of the list def.
- certdiv gated runner: live, auto-assembles the 48-elimination kit on bigcert RC=0
  (fallback t15 plan 2b documented).

HONEST ASSESSMENT: reduction proof complete and uploaded; nothing regressed; facP band
fully certified 32/32. The remaining distance to a kit-complete Band-C is now two known,
mechanical problems (stage-C chunking + the two ceiling skeletons), not open mathematics.
The genuinely open core stays H3, exactly as t30 recorded.

NEXT (t32): read mrd probe -> regenerate/verify stage C -> FacTableAll -> kit assembly.
