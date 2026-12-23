#!/usr/bin/env python3
"""auditgen_t31.py - STAGE 2 generator for the clamped-count audit (t31).

Reads the stage-1 #eval log, extracts K1/K2 (the two clamped DFS node counts),
and writes bandC_k2_audit_pins_t31.lean pinning each count by EQUALITY via
native_decide. Self-checks (all must pass or we exit 1):
  1. exactly two bare-integer lines found in the log (the #eval outputs)
  2. K1/K2 are positive ints (sanity: a tree was explored)
  3. generated file: exactly 2 `example :` pins, 1 import, comment blocks balanced
  4. literals in the file == K1/K2 parsed from the log (byte compare)
Deterministic: same log -> same bytes.
"""
import re, sys

log_path = sys.argv[1]
out_path = sys.argv[2]

lines = open(log_path, "r", encoding="utf-8", errors="replace").read().splitlines()
nums = [l.strip() for l in lines if re.fullmatch(r"\d+", l.strip())]
assert len(nums) == 2, f"expected exactly 2 bare-integer lines, got {len(nums)}: {lines[:10]}"
K1, K2 = int(nums[0]), int(nums[1])
assert K1 > 0 and K2 > 0, f"non-positive counts K1={K1} K2={K2}"

src = f"""import bandCRecDiv_stage

/-
bandC_k2_audit_pins_t31.lean - STAGE 2 of the clamped-count audit (NOTES t30
queue item 3), generated deterministically by auditgen_t31.py from
{log_path}.

K1 = {K1} (clamped DFS node count, skeleton 1: m=7, C=3380195, D=1824768;
unclamped JSON reference nodes=136133)
K2 = {K2} (clamped DFS node count, skeleton 2: m=6, C=125067215, D=65691648;
unclamped JSON reference nodes=406107)

Each pin re-evaluates its clamped tree EXACTLY ONCE inside native_decide and
asserts the emitted count by EQUALITY (stronger than the deleted inequality
cross-checks). Audit artifact - no soundness weight: the kit's eliminations
come from bandC_elimDiv_bigcert_t29, not from this file.
-/

example : {K1} = (bandC_rootRunDiv 7 3380195 1824768).2 := by native_decide
example : {K2} = (bandC_rootRunDiv 6 125067215 65691648).2 := by native_decide
"""

# self-check 3+4
assert src.count("import bandCRecDiv_stage") == 1
assert src.count("example :") == 2
assert src.count("/-") == 1 and src.count("-/") == 1, "comment blocks unbalanced"
assert f"example : {K1} = (bandC_rootRunDiv 7 3380195 1824768).2" in src
assert f"example : {K2} = (bandC_rootRunDiv 6 125067215 65691648).2" in src
assert src.startswith("import bandCRecDiv_stage\n\n")

open(out_path, "w", encoding="utf-8", newline="\n").write(src)
print(f"auditgen OK: K1={K1} K2={K2} -> {out_path}")
