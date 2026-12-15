# t305 push-recovery: server-side REST chain (blob -> tree -> commit -> PATCH ref) for the
# two local commits blocked by GitHub receive-pack "fatal error in commit_refs_rules" (500 x3).
# Transient 5xx on any API call is retried with backoff (NOTES line 37 lesson).
import json, subprocess, base64, os, tempfile, sys, time
os.chdir(r"C:\Users\George\Documents\Unsloth Studio\Projects\Math-problems-863f7f93\open-math-agents")
REPO = "El-Mallakh/open-math-agents"
BRANCH = "oma/handoff-2026-12-11"
COMMITS = ["b4b6351fd16", "678b0db49d7"]   # t304, t305 (local shas)

def gh(method, endpoint, payload=None, tries=6):
    cmd = ["gh", "api", endpoint, "--method", method]
    tf = None
    if payload is not None:
        tf = tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8")
        json.dump(payload, tf); tf.close()
        cmd += ["--input", tf.name]
    last = ""
    for a in range(tries):
        r = subprocess.run(cmd, capture_output=True, text=True)
        if r.returncode == 0:
            if tf: os.unlink(tf.name)
            return json.loads(r.stdout) if r.stdout.strip() else {}
        last = r.stderr
        if "429" in last:
            if tf: os.unlink(tf.name)
            if a < tries - 1:
                print(f"  429 on {endpoint} - backing off 45s (attempt {a+1}/{tries})", flush=True)
                time.sleep(45); continue
            raise RuntimeError(f"{method} {endpoint} FAILED 429 after {tries} tries")
        transient = any(t in last for t in ("502", "500", "503", "Server Error", "timed out"))
        if tf: os.unlink(tf.name)
        if transient and a < tries - 1:
            time.sleep(4 * (a + 1)); continue
        raise RuntimeError(f"{method} {endpoint} FAILED rc={r.returncode}: {last[:300]}")

ref = gh("GET", f"repos/{REPO}/git/refs/heads/{BRANCH}")
remote_sha = ref["object"]["sha"]
print("remote tip:", remote_sha, flush=True)
assert remote_sha.startswith("dd16b8d0ade"), "unexpected remote tip - abort"
parent_commit = gh("GET", f"repos/{REPO}/git/commits/{remote_sha}")
cur_tree = parent_commit["tree"]["sha"]
cur_parent = remote_sha
twins = []

for loc in COMMITS:
    msg = subprocess.check_output(["git", "log", "-1", "--format=%B", loc], text=True)
    ns = subprocess.check_output(["git", "diff", "--name-status", f"{cur_parent}..{loc}"], text=True).strip().splitlines()
    entries = []
    for line in ns:
        parts = line.split("\t")
        st, path = parts[0], parts[-1]
        if st.startswith("D"):
            entries.append({"path": path, "mode": "100644", "type": "blob", "sha": None})
            continue
        content = subprocess.check_output(["git", "show", f"{loc}:{path}"])
        blob = gh("POST", f"repos/{REPO}/git/blobs",
                  {"content": base64.b64encode(content).decode(), "encoding": "base64"})
        entries.append({"path": path, "mode": "100644", "type": "blob", "sha": blob["sha"]})
        time.sleep(1.5)   # pace content-creation calls (secondary rate limit)
    print(f"{loc}: {len(entries)} blobs OK", flush=True)
    tree = gh("POST", f"repos/{REPO}/git/trees", {"tree": entries, "base_tree": cur_tree})
    commit = gh("POST", f"repos/{REPO}/git/commits",
                {"message": msg, "tree": tree["sha"], "parents": [cur_parent]})
    print(f"  server commit -> {commit['sha']}  tree {tree['sha']}", flush=True)
    twins.append((loc, commit["sha"]))
    cur_tree = tree["sha"]; cur_parent = commit["sha"]

res = gh("PATCH", f"repos/{REPO}/git/refs/heads/{BRANCH}", {"sha": cur_parent, "force": True})
print("ref updated ->", res["object"]["sha"], flush=True)

subprocess.run(["git", "fetch", "origin", BRANCH], check=True)
subprocess.run(["git", "reset", "--hard", f"origin/{BRANCH}"], check=True)

ok = True
for loc, srv in twins:
    r = subprocess.run(["git", "diff", "--stat", loc, srv], capture_output=True, text=True)
    same = (r.stdout.strip() == "")
    print(f"tree-identity {loc} vs {srv}: {'IDENTICAL' if same else 'DIFFERS!!'}")
    ok &= same
r = subprocess.run(["git", "status", "-sb"], capture_output=True, text=True)
print(r.stdout.splitlines()[0])
print("PUSH_RECOVERY:", "SUCCESS" if ok else "TREE MISMATCH - INVESTIGATE")
sys.exit(0 if ok else 1)
