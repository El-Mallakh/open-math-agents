# t76 AUDIT BUNDLE GENERATOR.
# PURPOSE: emit 32 bundle modules covering the [7, 1.8e6) sieve audit as
#   4096-case .all-bool spans (440 comp + 440 corr lemmas, 27-28 per module),
#   the LOCKED design (t76 NOTES: ~24ms/case kernel floor, mega-spans infeasible).
#   Modules import audit_base_t76 (plistAt/infoAt/compB/corrB/bridges).
# DELETE WHEN: one-shot; delete after the 32 bundle oleans exist and the gate
#   generator imports them.
import sys
X = 1800000
LO = 7
SPAN = 4096
STAGE = "C:/fc/formal-conjectures/scratch_stage"
total = X - LO  # 1,799,993 q values
spans = []
s = 0
while s * SPAN < total:
    a = LO + s * SPAN
    n = min(SPAN, total - s * SPAN)
    spans.append((a, n))
    s += 1
lemmas = []
for (a, n) in spans:
    lemmas.append(("comp", a, n))
for (a, n) in spans:
    lemmas.append(("corr", a, n))
NB = 32
per = (len(lemmas) + NB - 1) // NB
made = 0
for b in range(NB):
    chunk = lemmas[b * per:(b + 1) * per]
    if not chunk:
        continue
    ns = "OMA.AuditBundleT76B" + str(b)
    out = ["/- t76 GENERATED (gen_audit_bundles_t76.py): sieve-audit bundle " + str(b) +
           " (" + str(len(chunk)) + " lemmas). Spans of " + str(SPAN) + " over [7, " + str(X) + "). -/",
           "", "import Mathlib", "import audit_base_t76", "", "namespace " + ns, ""]
    for (kind, a, n) in chunk:
        out += ["set_option maxRecDepth 1000000 in",
                "set_option maxHeartbeats 400000000 in",
                "theorem " + kind + "_s" + str(a) + " : (List.range " + str(n) + ").all (fun j => OMA.AuditBaseT76." + kind + "B (" + str(a) + " + j)) = true := by",
                "  decide", ""]
    out += ["end " + ns]
    open(STAGE + "/audit_bundle_t76_b" + str(b) + ".lean", "w", encoding="utf-8").write("\n".join(out) + "\n")
    made += 1
print("bundles:", made, "| lemmas:", len(lemmas), "| per-module:", per, "| spans:", len(spans), "| last span n:", spans[-1][1])
