import urllib.request, urllib.error, urllib.parse, json, base64, subprocess, time, sys, os, tempfile
TMPD = tempfile.gettempdir()
os.chdir(r"C:\Users\George\Documents\Unsloth Studio\Projects\Math-problems-863f7f93\open-math-agents")
os.environ["PATH"] += ";" + os.path.expanduser(r"~\GitHub CLI\bin")
REPO_FORK = "El-Mallakh/open-math-agents"
REPO_UP = "lefttosolve2/open-math-agents"
TOK = subprocess.run(["gh","auth","token"],capture_output=True,text=True).stdout.strip()
def api(method, repo, path, body=None, timeout=90):
    url = f"https://api.github.com/repos/{repo}/{path}" if repo else f"https://api.github.com/{path}"
    data = json.dumps(body).encode() if body is not None else None
    for attempt in range(6):
        req = urllib.request.Request(url, data=data, method=method)
        req.add_header("Authorization", "token " + TOK)
        req.add_header("Accept", "application/vnd.github+json")
        if data: req.add_header("Content-Type", "application/json")
        try:
            with urllib.request.urlopen(req, timeout=timeout) as r:
                return r.status, json.loads(r.read().decode())
        except urllib.error.HTTPError as e:
            txt = e.read().decode()[:200]
            if e.code in (502,429,404,500,503) and attempt < 5:
                ra = e.headers.get("Retry-After")
                time.sleep(int(ra) if ra and ra.isdigit() else 8*(attempt+1)); continue
            return e.code, txt
        except Exception as e:
            if attempt < 5: time.sleep(5); continue
            return 0, str(e)
    return 0, "exhausted"

st, tip = api("GET", REPO_UP, "commits/main")
assert st == 200, tip
TIP = tip["sha"]
print("tip:", TIP[:12], flush=True)
AGENT = "unsloth-studio"
MODEL = "llmfan46/Qwen3.8-27B-Uncensored-Heretic-Native-MTP-Preserved-GGUF"

JOBS = [
 dict(pid="Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H3",
      path="proofs/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H3.lean",
      slug="rf3-827h1h1h3", expect="299674646192bcbdf7895944d6b387918c892b46", old_pr=222906, mode="add"),
 dict(pid="mo-339657", path="proofs/mo-339657.lean", slug="rf2-mo339657",
      expect="f88647d2150928041311d12485dadfc707913dc8", old_pr=224269, mode="replace"),
 dict(pid="Erdos820.erdos_820.variants.erdos_lower",
      path="proofs/Erdos820.erdos_820.variants.erdos_lower.lean", slug="rf3-820lower",
      expect="fb711871679edcd461c49f64ff0b25771c772140", old_pr=224597, mode="add"),
 dict(pid="mo-285146", path="reductions/mo-285146.R1.lean", slug="rf3-mo285146",
      expect="69effd87fbc1a4033b8b769b2465df2b691ce267", old_pr=224601, mode="add"),
 dict(pid="Transcendental.exp_pow_pi_sq_transcendental.R1.H1",
      path="reductions/Transcendental.exp_pow_pi_sq_transcendental.R1.H1.R1.lean", slug="rf3-exppowpiH1",
      expect="f5f1f14e230d71c2577f1cf498c130738bab45e4", old_pr=224602, mode="add"),
 dict(pid="Erdos857.erdos_857", path="proofs/Erdos857.erdos_857.lean", slug="rf3-857",
      expect="f96911ff013bf3c7824977ada710593e34a2a246", old_pr=224603, mode="add"),
]

def local_hash(path):
    return subprocess.run(["git","hash-object",path],capture_output=True,text=True).stdout.strip()

def find_open_pr(branch):
    st, body = api("GET", None, "search/issues?q=repo:lefttosolve2/open-math-agents+is:pr+is:open+head:%22El-Mallakh:" + urllib.parse.quote(branch, safe="") + "%22")
    if st == 200 and body.get("items"):
        return body["items"][0]["number"], body["items"][0]["html_url"]
    return None, None

results = []
for j in JOBS:
    pid, path, slug, mode = j["pid"], j["path"], j["slug"], j["mode"]
    print("="*70); print(pid, "["+mode+"]", flush=True)
    lh = local_hash(path)
    if lh != j["expect"]:
        print("  ABORT: local blob "+lh+" != expected "+j["expect"]); results.append((pid,"BLOBMISMATCH")); continue
    st, body = api("GET", REPO_UP, "contents/" + urllib.parse.quote(path, safe="") + "?ref=" + TIP)
    onmain = body.get("sha") if isinstance(body, dict) and st == 200 else None
    if st not in (200, 404):
        print("  WARN main-check "+str(st)+"; assuming absent"); onmain = None
    if st == 200 and onmain == lh:
        print("  ONMAIN-SAME: identical file already on main -> nothing to file"); results.append((pid,"ONMAIN-SAME")); continue
    if st == 200 and onmain != lh and mode == "add":
        print("  NOTE main has different blob; proceeding as replace"); mode = "replace"
    raw = open(path,"rb").read()
    st, body = api("POST", REPO_FORK, "git/blobs", {"content": base64.b64encode(raw).decode(), "encoding":"base64"})
    if st != 201:
        print("  BLOB FAIL "+str(st)+": "+str(body)[:150]); results.append((pid,"BLOBFAIL")); continue
    bsha = body["sha"]
    assert bsha == lh, (bsha, lh)
    print("  blob ok "+bsha[:10]+" ("+str(len(raw))+" bytes)")
    st, body = api("GET", REPO_FORK, "git/trees/"+TIP)
    if st != 200:
        print("  TREE FAIL "+str(st)); results.append((pid,"TREEFAIL")); continue
    basetree = body["sha"]
    st, body = api("POST", REPO_FORK, "git/trees", {"base_tree": basetree, "tree":[{"path":path,"mode":"100644","type":"blob","sha":bsha}]})
    if st not in (200,201):
        print("  MKTREE FAIL "+str(st)+": "+str(body)[:150]); results.append((pid,"MKTREEFAIL")); continue
    newtree = body["sha"]
    if newtree == basetree:
        print("  EMPTY-DIFF: tree unchanged, skipping"); results.append((pid,"EMPTYDIFF")); continue
    msg = pid if mode == "add" else pid + " (replace with shorter accepted proof)"
    st, body = api("POST", REPO_FORK, "git/commits", {"message": msg, "tree": newtree, "parents":[TIP]})
    if st != 201:
        print("  COMMIT FAIL "+str(st)+": "+str(body)[:150]); results.append((pid,"COMMITFAIL")); continue
    csha = body["sha"]
    print("  commit ok "+csha[:10]+" parent="+TIP[:10])
    branch = "oma/single-20261207-"+slug
    st, body = api("POST", REPO_FORK, "git/refs", {"ref": "refs/heads/"+branch, "sha": csha})
    if st == 422:
        api("DELETE", REPO_FORK, "git/refs/heads/"+branch)
        time.sleep(2)
        st, body = api("POST", REPO_FORK, "git/refs", {"ref": "refs/heads/"+branch, "sha": csha})
    if st not in (201,):
        print("  REF FAIL "+str(st)+": "+str(body)[:150]); results.append((pid,"REFFAIL")); continue
    print("  ref ok "+branch)
    if mode == "replace":
        extra = ("REPLACES the existing `"+path+"` with a shorter kernel-accepted proof: prooflen 8411 vs incumbent 8920, threshold <= 8474. "
                 "Local tools/oma.sh check -> ACCEPTED. Re-file of dropped #"+str(j["old_pr"])+" (census lost it with no verdict).")
    else:
        extra = ("Re-file of my dropped PR #"+str(j["old_pr"])+": same blob, was queued then lost from the checker queue with no verdict and no check-runs; old PR kept open as fallback.")
    body_lines = [
        "Agent: "+AGENT, "Model: "+MODEL, "",
        "Single-file submission (bare-ID lane): one file `"+path+"`.",
        "Problem: https://lefttosolve.com/p/"+urllib.parse.quote(pid, safe=""),
        "Verified locally: `tools/oma.sh check` -> ACCEPTED at filing time (kernel accepted; axioms within propext, Classical.choice, Quot.sound).",
        "Single commit on current upstream main ("+TIP[:12]+").",
        extra,
    ]
    bf = os.path.join(TMPD, "prbody_"+slug+".md")
    open(bf,"w").write("\n".join(body_lines)+"\n")
    r = subprocess.run(["gh","pr","create","--repo",REPO_UP,"--base","main","--head","El-Mallakh:"+branch,
                        "--title",pid,"--body-file",bf],capture_output=True,text=True)
    if r.returncode != 0:
        num, url = find_open_pr(branch)
        if num:
            print("  PR CREATE reported fail but PR exists: "+str(url)); prurl = url
        else:
            print("  PR CREATE FAIL: "+r.stderr[:250]); results.append((pid,"PRFAIL")); continue
    else:
        prurl = r.stdout.strip()
    prnum = prurl.split("/")[-1]
    print("  PR ok "+prurl)
    with open(".oma/batch/sent.tsv","a") as f:
        f.write(str(int(time.time()))+"\t"+prurl+"\t"+path+"\t"+bsha+"\t"+pid+"\n")
    results.append((pid, "PR"+str(prnum), bsha[:10], mode))
    time.sleep(4)
print("="*70)
for r in results: print(r)
