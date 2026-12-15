#!/usr/bin/env python3
"""t212: GENERALIZED detached runner for standalone `lake env lean` compiles
(from /c/fc/formal-conjectures). Usage: run_lean_t212.py <lean-file> <log-path>
Writes the compile log AND the RC= line itself, then a .done marker next to the
log, so a polling call can detect completion (t211 lesson: the tool reaps
background jobs at call exit - DETACHED_PROCESS | CREATE_NEW_PROCESS_GROUP is
mandatory; nohup+&+disown dies). Disposable infra (KEEP for reproducibility)."""
import pathlib, subprocess, sys

SANDBOX = pathlib.Path(r"C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/sandbox")

def main():
    lean_rel, log_rel = sys.argv[1], sys.argv[2]
    lean = (SANDBOX / lean_rel) if not pathlib.Path(lean_rel).is_absolute() else pathlib.Path(lean_rel)
    log = SANDBOX / log_rel
    done = log.with_suffix(log.suffix + ".done")
    if done.exists():
        done.unlink()
    with open(log, "w", encoding="utf-8") as f:
        p = subprocess.run(
            ["lake", "env", "lean", str(lean)],
            cwd=r"C:\fc\formal-conjectures", stdout=f, stderr=subprocess.STDOUT)
        f.write(f"RC={p.returncode}\n")
    done.touch()

if __name__ == "__main__":
    main()
