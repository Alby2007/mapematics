"""Upload large gitignored pipeline outputs to the HF dataset repo
cybercatcatcher/mapematics-data (private), and write data/MANIFEST.md.

Scope: untracked files under data/ larger than 1 MB — the regenerable outputs
the git repo deliberately does not carry. Resumable: files already recorded in
data/.upload_state.json with matching sha256 are skipped.
"""
import hashlib
import json
import os
import subprocess
import sys
import time

from huggingface_hub import HfApi

REPO = "cybercatcatcher/mapematics-data"
STATE = "data/.upload_state.json"
MANIFEST = "data/MANIFEST.md"
MIN_SIZE = 1_000_000


def load_token():
    if os.environ.get("HF_TOKEN"):
        return os.environ["HF_TOKEN"]
    if os.path.exists(".env"):
        for line in open(".env", encoding="utf-8"):
            line = line.strip()
            if line.startswith("HF_TOKEN="):
                return line.split("=", 1)[1].strip().strip('"').strip("'")
    return None


def sha256_of(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(8 * 1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def inventory():
    out = []
    for root, _dirs, files in os.walk("data"):
        for fn in files:
            p = os.path.join(root, fn).replace(os.sep, "/")
            if p in (MANIFEST, STATE):
                continue
            sz = os.path.getsize(p)
            if sz < MIN_SIZE:
                continue
            r = subprocess.run(["git", "ls-files", "--error-unmatch", p], capture_output=True)
            if r.returncode == 0:
                continue  # tracked in git — the repo carries it
            out.append((p, sz))
    return sorted(out)


def main():
    token = load_token()
    if not token:
        print("no HF_TOKEN — cannot upload", flush=True)
        return 2
    api = HfApi(token=token)
    api.create_repo(REPO, repo_type="dataset", private=True, exist_ok=True)

    state = {}
    if os.path.exists(STATE):
        state = json.load(open(STATE, encoding="utf-8"))

    files = inventory()
    print(f"{len(files)} files to consider", flush=True)
    rows = []
    for path, size in files:
        digest = sha256_of(path)
        already = state.get(path, {})
        if already.get("sha256") == digest:
            print(f"skip (already uploaded): {path}", flush=True)
            rows.append({"path": path, "size": size, "sha256": digest, "uploaded": True})
            continue
        print(f"uploading {path} ({size/1e6:.0f} MB)...", flush=True)
        t0 = time.time()
        api.upload_file(
            path_or_fileobj=path,
            path_in_repo=path,
            repo_id=REPO,
            repo_type="dataset",
        )
        dt = time.time() - t0
        print(f"  done in {dt:.0f}s", flush=True)
        state[path] = {"sha256": digest}
        json.dump(state, open(STATE, "w", encoding="utf-8"))
        rows.append({"path": path, "size": size, "sha256": digest, "uploaded": True})

    rev = api.dataset_info(REPO).sha
    with open(MANIFEST, "w", encoding="utf-8", newline="\n") as f:
        f.write("# Large regenerable outputs — HF dataset manifest\n\n")
        f.write(f"Dataset: https://huggingface.co/datasets/{REPO} (private)\n")
        f.write(f"Revision: `{rev}`\n\n")
        f.write("These files are regenerable pipeline outputs, gitignored or stripped\n")
        f.write("from git history (see docs/history-rewrite.md). They complete the repo\n")
        f.write("for anyone reproducing the analyses without rerunning extraction.\n\n")
        f.write("| path | size (bytes) | sha256 |\n|---|---|---|\n")
        for r in rows:
            f.write(f"| {r['path']} | {r['size']} | {r['sha256']} |\n")
        # preserve manually-maintained additions sections (Brief 9-13)
        if os.path.exists(MANIFEST + '.additions'):
            with open(MANIFEST + '.additions', encoding='utf-8') as af:
                f.write('\n' + af.read().strip() + '\n')
    print(f"manifest written, revision {rev[:12]}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
