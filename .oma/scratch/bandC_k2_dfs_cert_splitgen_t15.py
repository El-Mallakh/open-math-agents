import io, os
base = r"C:\Users\George\Documents\Unsloth Studio\Projects\Math-problems-863f7f93\open-math-agents"
full = os.path.join(base, "unsloth-tmp", "bandC_k2_dfs_cert.lean")
lines = open(full, encoding="utf-8").read().splitlines(keepends=True)
# find the GENERATED CERTIFICATE SECTION banner (3-line banner: ====, -- GENERATED..., ====)
idx = None
for i, l in enumerate(lines):
    if l.startswith("-- GENERATED CERTIFICATE SECTION"):
        idx = i - 1  # the ==== line above it
        break
assert idx is not None and lines[idx].startswith("-- ===="), "marker not found"
section = "".join(lines[idx:])
n_examples = section.count("example :")
assert n_examples == 83, n_examples
header = """import bandC_k2_dfs_core

/-
bandC_k2_dfs_cert_split.lean (t15, GENERATED from bandC_k2_dfs_cert.lean by
.oma/scratch/bandC_k2_dfs_cert_splitgen_t15.py - do not edit by hand).

SPLIT-COMPILE variant of bandC_k2_dfs_cert.lean: the t13 kernel core
(bandC_k2_dfs_core.lean, RC=0 at t13, zero sorry) is consumed as a prebuilt
olean instead of being re-elaborated in-process. This keeps the certificate
file's own footprint tiny (83 small examples + native_decide evals only) and
immune to the memory-pressure OOM that killed the single-file runs r1/r2
(INTERNAL PANIC: out of memory, both logs end at core line ~1616; the
generated section was never reached in those runs).

Build recipe:
  1. cd /c/fc/formal-conjectures
     cp <this repo>/unsloth-tmp/bandC_k2_dfs_core.lean .
     lake env lean -o bandC_k2_dfs_core.olean bandC_k2_dfs_core.lean
     mv bandC_k2_dfs_core.olean <this repo>/unsloth-tmp/oleans/
  2. lake env bash -c 'LEAN_PATH="<repo>\\unsloth-tmp\\oleans;$LEAN_PATH" \\
     lean "<repo>\\unsloth-tmp\\bandC_k2_dfs_cert_split.lean"'

Content is byte-identical to the generated section of the single-file cert:
28 cap-effective dfs eliminations + exact node-count cross-checks,
13 sound_dead eliminations, 7 ceiling dfs eliminations + one-sided
JSON-nodes <= Lean-nodes cross-checks.
-/

"""
out = header + section
for dst in (os.path.join(base, "unsloth-tmp", "bandC_k2_dfs_cert_split.lean"),
            os.path.join(base, ".oma", "scratch", "bandC_k2_dfs_cert_split.lean")):
    open(dst, "w", encoding="utf-8", newline="\n").write(out)
    print("wrote", dst, len(out.splitlines()), "lines")
# also save the splitter generator
gen = os.path.join(base, ".oma", "scratch", "bandC_k2_dfs_cert_splitgen_t15.py")
open(gen, "w", encoding="utf-8").write(open(__file__.replace("\\","/"), encoding="utf-8").read() if os.path.exists(__file__) else "# inline splitter (t15)\n")
print("examples:", n_examples, "| section starts at full-file line", idx+1)
