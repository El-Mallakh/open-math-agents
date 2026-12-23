#!/usr/bin/env python3
# make_certdiv_t37.py - generate bandC_k2_dfs_cert_div_t37.lean from the t30 kit.
# t37 route: the bigcert import (bandC_elimDiv_bigcert_t29) is replaced by the
# split-certificate trunks (trunk_t37_s1 / trunk_t37_s2, exporting
# elimDiv_s1_t37 / elimDiv_s2_t37). Exact-string patches + self-checks only;
# no other line of the kit is touched (the 46 native_decide sites and all
# cross-checks stay byte-identical to the stubcheck-validated t30 kit).
import re, sys

SRC = "bandC_k2_dfs_cert_div_t30.lean"
DST = "bandC_k2_dfs_cert_div_t37.lean"

src = open(SRC, encoding="utf-8").read()

PATCHES = [
    # (old, new, expected_count)
    ("import bandC_elimDiv_bigcert_t29\n",
     "import trunk_t37_s1\nimport trunk_t37_s2\n", 1),
    ("certified eliminations elimDiv_s1 / elimDiv_s2, proved in" + chr(10) + "bandC_elimDiv_bigcert_t29.lean (imported above; module = file basename):" + chr(10),
     "certified eliminations elimDiv_s1_t37 / elimDiv_s2_t37, proved in" + chr(10) + "trunk_t37_s1.lean / trunk_t37_s2.lean (imported above; split-certificate route, t37):" + chr(10), 1),
    ("example : \u00ac BandCSol 7 3380195 1824768 := elimDiv_s1",
     "example : \u00ac BandCSol 7 3380195 1824768 := elimDiv_s1_t37", 1),
    ("example : \u00ac BandCSol 6 125067215 65691648 := elimDiv_s2",
     "example : \u00ac BandCSol 6 125067215 65691648 := elimDiv_s2_t37", 1),
]

out = src
for old, new, n in PATCHES:
    c = out.count(old)
    assert c == n, f"patch {old[:60]!r}: found {c}, expected {n}"
    out = out.replace(old, new)

# self-checks (same shape as certdivgen_t30's 9-point check)
checks = [
    ("import trunk_t37_s1", 1),
    ("import trunk_t37_s2", 1),
    ("import bandC_elimDiv_bigcert_t29", 0),
    ("import bandC_k2_dfs_core", 1),
    (":= elimDiv_s1_t37", 1),
    (":= elimDiv_s2_t37", 1),
    ("bandC_elim", 46),          # unchanged kit bodies
    # the unclamped cross-check LINES are deleted in t30; the two numbers
    # survive ONLY inside the /- -/ header block comment (dead text):
    ("136133 <=", 1),
    ("406107 <=", 1),
]
for pat, n in checks:
    c = len(re.findall(re.escape(pat), out))
    assert c == n, f"self-check {pat!r}: {c} != {n}"

# diff-invariance: every native_decide / bandC_elim occurrence in the t30 kit
# survives byte-identical (the t37 patch touches ONLY the 4 patched sites)
for pat in ("native_decide", "bandC_elim "):  # trailing space: kit bodies only,
    # not the bandC_elimDiv_bigcert_t29 import/comment refs the patch removes
    cs, co = src.count(pat), out.count(pat)
    assert cs == co, f"invariance {pat!r}: t30={cs} t37={co}"
print(f"invariance OK: native_decide x{src.count('native_decide')}, bandC_elim-body x{src.count('bandC_elim ')} unchanged")

open(DST, "w", encoding="utf-8", newline="\n").write(out)
print(f"OK {DST} written, {len(out)} bytes, all self-checks pass")

# stub variant for the PRE-S1/s2-independent stubcheck: real s1 import,
# s2 import replaced by an axiom stub (the only unproved ref).
stub = out.replace("import trunk_t37_s2\n",
    "axiom elimDiv_s2_t37_stub : \u00ac BandCSol 6 125067215 65691648\n")
stub = stub.replace("example : \u00ac BandCSol 6 125067215 65691648 := elimDiv_s2_t37",
    "example : \u00ac BandCSol 6 125067215 65691648 := elimDiv_s2_t37_stub")
assert "import trunk_t37_s2" not in stub
assert stub.count("elimDiv_s2_t37_stub") == 2
open("bandC_k2_dfs_cert_div_t37_stubcheck.lean", "w", encoding="utf-8", newline="\n").write(stub)
print("OK stubcheck variant written (real s1, axiom s2 stub)")
