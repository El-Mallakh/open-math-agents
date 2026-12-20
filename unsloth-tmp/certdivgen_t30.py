#!/usr/bin/env python3
# certdivgen_t30.py - generate bandC_k2_dfs_cert_div_t30.lean from bandC_k2_dfs_cert_split.lean
# R3 wiring swap: the two OOM ceiling skeletons rewired to elimDiv_s1 / elimDiv_s2
# (bandC_elimDiv_bigcert_t29.lean); their two unclamped node-count cross-check lines deleted.
import io, os, re
S = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(S, "bandC_k2_dfs_cert_split.lean")
text = io.open(src, encoding="utf-8").read()

pairs = [
    ("""example : \u00ac BandCSol 7 3380195 1824768 :=
  bandC_elim 7 3380195 1824768 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : 136133 \u2264 (bandC_rootRun 7 3380195 1824768).2 := by native_decide""",
     """example : \u00ac BandCSol 7 3380195 1824768 := elimDiv_s1"""),
    ("""example : \u00ac BandCSol 6 125067215 65691648 :=
  bandC_elim 6 125067215 65691648 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : 406107 \u2264 (bandC_rootRun 6 125067215 65691648).2 := by native_decide""",
     """example : \u00ac BandCSol 6 125067215 65691648 := elimDiv_s2"""),
]
for old, new in pairs:
    assert text.count(old) == 1, f"site not unique/found: count={text.count(old)}"
    text = text.replace(old, new)

old_imp = "import bandC_k2_dfs_core\n"
assert text.count(old_imp) == 1
text = text.replace(old_imp, "import bandC_k2_dfs_core\nimport bandC_elimDiv_bigcert_t29\n", 1)

note = """/-
bandC_k2_dfs_cert_div_t30.lean (t30, GENERATED from bandC_k2_dfs_cert_split.lean by
.oma/scratch/certdivgen_t30.py - do not edit by hand).

R3 WIRING SWAP of the t16 open step: the TWO ceiling skeletons whose unclamped
native_decide root runs OOM (t15/t16 measurement) are rewired to the clamped +
certified eliminations elimDiv_s1 / elimDiv_s2, proved in
bandC_elimDiv_bigcert_t29.lean (imported above; module = file basename):
  skeleton 1: m=7, C=3380195,   D=1824768   (136,133 unclamped DFS nodes)
  skeleton 2: m=6, C=125067215, D=65691648  (406,107 unclamped DFS nodes)
The two one-sided unclamped node-count cross-check lines
  (136133 <= (bandC_rootRun 7 3380195 1824768).2,
   406107 <= (bandC_rootRun 6 125067215 65691648).2)
are DELETED with their sites: they re-evaluate the OOM unclamped trees, and the
clamped tree's node count is a NEW quantity (recompute once, after bigcert RC=0,
and re-add as K <= (bandC_rootRunDiv m C D).2 audit lines if desired).
Everything else is byte-identical to the split cert.
-/

"""
end = text.index("-/") + 2
text = text[:end] + "\n" + note + text[end:]

old_desc = "28 cap-effective dfs eliminations + exact node-count cross-checks,\n13 sound_dead eliminations, 7 ceiling dfs eliminations + one-sided\nJSON-nodes <= Lean-nodes cross-checks."
if old_desc in text:
    text = text.replace(old_desc, "28 cap-effective dfs eliminations + exact node-count cross-checks,\n13 sound_dead eliminations, 7 ceiling dfs eliminations (2 of them via the\nt30 clamped elimDiv wiring, 5 one-sided JSON-nodes <= Lean-nodes cross-checks\nretained; the 2 deleted cross-checks are documented above).")

out = os.path.join(S, "bandC_k2_dfs_cert_div_t30.lean")
io.open(out, "w", encoding="utf-8", newline="\n").write(text)

t = io.open(out, encoding="utf-8").read()
body = re.sub(r"/\-.*?-/", "", t, count=0, flags=re.S)
body = "\n".join(l for l in body.splitlines() if not l.strip().startswith("--"))
checks = {
  "BandCSol examples == 48": body.count("example : \u00ac BandCSol") == 48,
  "bandC_elim bodies == 46": len(re.findall(r"bandC_elim \d+ \d+ \d+ \(by decide\)", body)) == 46,
  "elimDiv_s1 == 1": body.count("elimDiv_s1") == 1,
  "elimDiv_s2 == 1": body.count("elimDiv_s2") == 1,
  "no unclamped s1 rootRun": "bandC_rootRun 7 3380195" not in body,
  "no unclamped s2 rootRun": "bandC_rootRun 6 125067215" not in body,
  "import line": "import bandC_elimDiv_bigcert_t29" in t,
  "native_decide lines == 33": body.count(":= by native_decide") == 33,
  "comment blocks balanced": t.count("/-") == t.count("-/"),
}
bad = [k for k, v in checks.items() if not v]
for k, v in checks.items(): print(("PASS " if v else "FAIL ") + k)
raise SystemExit(1 if bad else 0)
