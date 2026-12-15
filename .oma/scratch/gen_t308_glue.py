#!/usr/bin/env python3
"""gen_t308_glue.py - build glue_bridge_t308.lean = census_bridge_t307.lean
VERBATIM + glue_section_t308.txt. Asserts clean, idempotent, mirrors to
unsloth-tmp/."""
import os

HERE = os.path.dirname(os.path.abspath(__file__))
BASE = os.path.dirname(os.path.dirname(HERE))  # .oma/scratch -> repo root
CENSUS = os.path.join(BASE, ".oma", "scratch", "census_bridge_t307.lean")
SECTION = os.path.join(BASE, ".oma", "scratch", "glue_section_t308.txt")
OUT_SCRATCH = os.path.join(BASE, ".oma", "scratch", "glue_bridge_t308.lean")
OUT_MIRROR = os.path.join(BASE, "unsloth-tmp", "glue_bridge_t308.lean")
BORDER = "-- ============================================================"

def main():
    with open(CENSUS, "r", encoding="utf-8") as f:
        census = f.read()
    with open(SECTION, "r", encoding="utf-8") as f:
        glue = f.read()
    assert census.startswith("import Mathlib"), "census must start with import"
    for marker in ["theorem census_card_ge_34", "abbrev ValidPrime",
                   "#print axioms eq_bottom34_of_mass"]:
        assert marker in census, "census missing " + marker
    # "sorry" may appear only in the header docstring prose ("zero sorry")
    assert census.count("sorry") == 1, "census: unexpected sorry count"
    assert "sorry" not in glue, "glue section must be sorry-free"
    if not census.endswith("\n"):
        census += "\n"
    out = census + glue
    assert out.startswith("import Mathlib")
    for marker in ["theorem cast_sum_one_div", "theorem lit_cast_t308",
                   "theorem R_to_Q (L", "theorem census_step",
                   "#print axioms census_step"]:
        assert marker in out, "output missing " + marker
    assert out.count("sorry") == 1, "output: only the header-prose sorry may remain"
    # house rule: comment header block ends with a blank line before first /--
    assert (BORDER + "\n\n/-- Cast lemma") in out, "header blank-line rule"
    idx = out.index("-- T308 GLUE SECTION")
    assert out[:idx].endswith(BORDER + "\n"), "glue header border intact"
    assert out.startswith(census.rstrip("\n") + "\n\n"), "glue starts after census + one blank line"
    with open(OUT_SCRATCH, "w", encoding="utf-8", newline="\n") as f:
        f.write(out)
    with open(OUT_MIRROR, "w", encoding="utf-8", newline="\n") as f:
        f.write(out)
    with open(OUT_SCRATCH, "rb") as f1, open(OUT_MIRROR, "rb") as f2:
        assert f1.read() == f2.read(), "mirror mismatch"
    with open(OUT_SCRATCH, "r", encoding="utf-8") as f:
        assert f.read() == out, "idempotence"
    print("OK glue_bridge_t308.lean:", out.count("\n"), "lines (census",
          census.count("\n"), "+ glue", out.count("\n") - census.count("\n"),
          "), mirror identical, asserts clean")

if __name__ == "__main__":
    main()
