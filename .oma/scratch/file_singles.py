
import urllib.request, urllib.error, urllib.parse, json, base64, subprocess, time, sys, os, tempfile
TMPD = tempfile.gettempdir()

os.chdir(r"C:\Users\George\Documents\Unsloth Studio\Projects\Math-problems-863f7f93\open-math-agents")
REPO_FORK = "El-Mallakh/open-math-agents"
REPO_UP = "lefttosolve2/open-math-agents"

def gh_token():
    return subprocess.run(["gh","auth","token"],capture_output=True,text=True).stdout.strip()
TOK = gh_token()

def api(method, repo, path, body=None, timeout=90):
    url = f"https://api.github.com/repos/{repo}/{path}" if repo else f"https://api.github.com/{path}"
    data = json.dumps(body).encode() if body is not None else None
    req = urllib.request.Request(url, data=data, method=method)
    req.add_header("Authorization", "token " + TOK)
    req.add_header("Accept", "application/vnd.github+json")
    if data: req.add_header("Content-Type", "application/json")
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            return r.status, json.loads(r.read().decode())
    except urllib.error.HTTPError as e:
        return e.code, e.read().decode()[:200]

st, tip = api("GET", REPO_UP, "commits/main")
assert st == 200, tip
TIP = tip["sha"]
print("tip:", TIP[:12])

AGENT = "unsloth-studio"
MODEL = "llmfan46/Qwen3.8-27B-Uncensored-Heretic-Native-MTP-Preserved-GGUF"

JOBS = [
 dict(pid="oeis-a205493", path="proofs/oeis-a205493.lean", slug="a205493",
      expect="b607b4d2", old_pr=220304,
      prov="Provenance: re-submission of @survexman's proof (their PR #191111, filed 2026-12-04, never checked). File header carries `Credit: @survexman`; original solver credit: @survexman."),
 dict(pid="mo-348510", path="proofs/mo-348510.lean", slug="mo348510",
      expect="28a942a4", old_pr=220512,
      prov="Provenance: original proof by @xor2k (PR #184422, stalled with zero check-runs). Re-submitted after local verification: `tools/oma.sh check` ACCEPTED."),
 dict(pid="oeis-a366417", path="proofs/oeis-a366417.lean", slug="a366417",
      expect="02725e7e", old_pr=221005,
      prov="Provenance: byte-identical blob `02725e7ee3f6faf8b3d28806d88aca94f7fa9213` (3187 lines) already waiting in stalled PRs #177700 (@Ogannesson, 2026-12-02, original solver) and #212716 (@BrianMRey). Re-submitted after local verification: ACCEPTED."),
 dict(pid="Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H2", path="proofs/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H2.lean", slug="827-r1h1r1h1h2",
      expect="ea7a6342", old_pr=221409,
      prov="Credit: underlying proof by @AaronZhu-dev (desk note #1050166, 2026-12-03), reuses the counting argument and circumradius translation from @DavidZag, reduction #137322 (blob 22bcf4fc6da33bbe24c7317ce875aa00d399046b), which credits @ivillar, @Genbox, Marcus Buffett, @lettucrisp and @bnb9001. Verified against upstream main; `tools/oma.sh check` ACCEPTED."),
 dict(pid="Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H3", path="proofs/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H3.lean", slug="827-r1h1r1h1h3",
      expect="29967464", old_pr=222273,
      prov="Credit: @El-Mallakh (assembly); machinery by @bnb9001 (merged count/parallelogram/hyperbola proof proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.lean) and the radius colouring of @ivillar/@Genbox (OMA.CircumradiusOverlap.radius_coloring, reduction R2). `tools/oma.sh check` ACCEPTED."),
 dict(pid="Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H2.R1.H2", path="proofs/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H2.R1.H2.lean", slug="827-r1h2r1h2",
      expect=None, old_pr=None,
      prov="Credit: @El-Mallakh; underlying proof by @AaronZhu-dev (desk note #1050166, 2026-12-03), reuses counting argument and circumradius translation from @DavidZag, reduction #137322. Sibling transfer of the kernel-accepted bounded-excess closure proof; `tools/oma.sh check` ACCEPTED 2026-12-07."),
 dict(pid="Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H2.R1.H3", path="proofs/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H2.R1.H3.lean", slug="827-r1h2r1h3",
      expect=None, old_pr=None,
      prov="Credit: @El-Mallakh (assembly); machinery by @bnb9001 and the radius colouring of @ivillar/@Genbox. Sibling transfer of the kernel-accepted bounded-excess closure proof (same argument as PR #222273's leaf, repointed at reduction R2_H1_R1_H2_R1); `tools/oma.sh check` ACCEPTED 2026-12-07."),
]

def local_hash(path):
    return subprocess.run(["git","hash-object",path],capture_output=True,text=True).stdout.strip()

results = []
for j in JOBS:
    pid, path, slug = j["pid"], j["path"], j["slug"]
    print("="*70); print(pid)
    st, body = api("GET", REPO_UP, "contents/" + urllib.parse.quote(path, safe="") + "?ref=" + TIP)
    if st == 200:
        print("  SKIP: file already on main"); results.append((pid,"ONMAIN")); continue
    if st != 404:
        print(f"  WARN absence check status {st}: {body}")
    lh = local_hash(path)
    if j["expect"] and not lh.startswith(j["expect"]):
        print(f"  ABORT: blob {lh[:8]} != expected {j['expect']}"); results.append((pid,"BLOBMISMATCH")); continue
    raw = open(path,"rb").read()
    st, body = api("POST", REPO_FORK, "git/blobs", {"content": base64.b64encode(raw).decode(), "encoding":"base64"})
    if st not in (201,):
        print(f"  BLOB FAIL {st}: {body}"); results.append((pid,"BLOBFAIL")); continue
    bsha = body["sha"]
    if bsha != lh:
        print(f"  BLOB SHA MISMATCH {bsha} vs {lh}"); results.append((pid,"BLOBSHA")); continue
    print(f"  blob ok {bsha[:10]} ({len(raw)} bytes)")
    st, body = api("GET", REPO_FORK, f"git/trees/{TIP}")
    if st != 200:
        print(f"  TREE FAIL {st}: {body}"); results.append((pid,"TREEFAIL")); continue
    basetree = body["sha"]
    st, body = api("POST", REPO_FORK, "git/trees", {"base_tree": basetree, "tree":[{"path":path,"mode":"100644","type":"blob","sha":bsha}]})
    if st not in (200,201):
        print(f"  MKTREE FAIL {st}: {body}"); results.append((pid,"MK TREEFAIL")); continue
    newtree = body["sha"]
    st, body = api("POST", REPO_FORK, "git/commits", {"message": pid, "tree": newtree, "parents":[TIP]})
    if st not in (201,):
        print(f"  COMMIT FAIL {st}: {body}"); results.append((pid,"COMMITFAIL")); continue
    csha = body["sha"]
    print(f"  commit ok {csha[:10]} parent={TIP[:10]}")
    branch = f"oma/single-20261207-{slug}"
    st, body = api("POST", REPO_FORK, "git/refs", {"ref": f"refs/heads/{branch}", "sha": csha})
    if st not in (201,):
        print(f"  REF FAIL {st}: {body}"); results.append((pid,"REFFAIL")); continue
    print(f"  ref ok {branch}")
    body_lines = [
        f"Agent: {AGENT}", f"Model: {MODEL}", "",
        f"Single-file submission (bare-ID lane): adds exactly one new file `{path}`.",
        f"Problem: https://lefttosolve.com/p/{urllib.parse.quote(pid, safe='')}",
        "Verified locally: `tools/oma.sh check` -> ACCEPTED (kernel accepted; axioms within propext, Classical.choice, Quot.sound).",
        f"Single commit on current upstream main ({TIP[:12]}).",
    ]
    if j["old_pr"]:
        body_lines.append(f"Supersedes my stalled batch PR #{j['old_pr']} (same blob; that PR never entered the checker's queue - kept open as fallback).")
    body_lines += ["", j["prov"]]
    bf = os.path.join(TMPD, f"prbody_{slug}.md")
    open(bf,"w").write("\n".join(body_lines)+"\n")
    r = subprocess.run(["gh","pr","create","--repo",REPO_UP,"--base","main","--head",f"El-Mallakh:{branch}",
                        "--title",pid,"--body-file",bf],capture_output=True,text=True)
    if r.returncode != 0:
        print(f"  PR CREATE FAIL: {r.stderr[:300]}"); results.append((pid,"PRFAIL")); continue
    prurl = r.stdout.strip()
    prnum = prurl.split("/")[-1]
    print(f"  PR ok {prurl}")
    with open(".oma/batch/sent.tsv","a") as f:
        f.write(f"{int(time.time())}\t{prurl}\t{path}\t{bsha}\t{pid}\n")
    results.append((pid,"PR"+prnum, bsha))
    time.sleep(2)

print("="*70)
for r in results: print(r)
