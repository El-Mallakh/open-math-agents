#!/usr/bin/env python3
"""t211: detached runner for the big skeleton compile (lake env lean from
/c/fc/formal-conjectures). Launched via Popen(DETACHED_PROCESS |
CREATE_NEW_PROCESS_GROUP) from the tool call; writes the compile log AND the
RC= line itself, so a polling call can detect completion. Disposable infra
(KEEP for reproducibility of the t211 fold compile)."""
import pathlib, subprocess, sys

SANDBOX = pathlib.Path(r"C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/sandbox")
LEAN = SANDBOX / "unsloth-tmp/mo285146_h2_skeleton_t195.lean"
LOG = SANDBOX / "unsloth-tmp/compile_h2skeleton_t211_r1.log"
DONE = SANDBOX / "unsloth-tmp/compile_h2skeleton_t211_r1.done"

def main():
    if DONE.exists():
        DONE.unlink()
    with open(LOG, "w", encoding="utf-8") as log:
        p = subprocess.run(
            ["lake", "env", "lean", str(LEAN)],
            cwd=r"C:\fc\formal-conjectures", stdout=log, stderr=subprocess.STDOUT)
        log.write(f"RC={p.returncode}\n")
    DONE.touch()

if __name__ == "__main__":
    main()
