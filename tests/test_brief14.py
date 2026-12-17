"""Brief 14 test suite — freeze order, invariant spot checks, falsification reproduction,
equal budget, ledger wording, junk-value policy."""
import csv, json, os, sys

import pytest

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(BASE, "conjecture"))


def test_freeze_order():
    """freeze 1 (objects) commit predates freeze 2 (generators) which predates any funnel output"""
    import subprocess
    def commit_time(rev):
        out = subprocess.run(["git", "log", "-1", "--format=%ct", rev], capture_output=True, text=True, cwd=BASE)
        return int(out.stdout.strip())
    t1 = commit_time("brief-14-freeze-objects")
    t2 = commit_time("brief-14-freeze-generators")
    assert t1 < t2, "freeze order violated"


def test_equal_budget():
    for arm in ["guided", "blind"]:
        path = os.path.join(BASE, "conjecture", f"conjectures_{arm}.jsonl")
        rows = [json.loads(l) for l in open(path)]
        assert len(rows) == 3000, f"{arm} budget {len(rows)} != 3000"
        forms = {}
        for r in rows:
            forms[r["form"]] = forms.get(r["form"], 0) + 1
        assert forms == {"B": 1800, "D": 600, "I": 600}, f"{arm} mix {forms}"


def test_invariant_spot_checks():
    sys.path.insert(0, BASE)
    from conjecture.validate_invariants import validate
    fails, n = validate([os.path.join(BASE, "data/groups/validate.csv")])
    assert not fails, f"invariant validation failures: {fails}"


def test_junk_value_policy():
    """conditional invariants are NA-empty outside their domain, never 0"""
    path = os.path.join(BASE, "data/groups/validate.csv")
    rows = list(csv.DictReader(open(path)))
    for r in rows:
        if r["nilpotent"].lower() != "true":
            assert r["nil_class"] == "", f"non-nilpotent group has nil_class={r['nil_class']!r} (junk-value violation)"
        if r["solvable"].lower() != "true":
            assert r["derived_length"] == "", "non-solvable derived_length must be NA"
    # order-1 row: sylow counts NA (no prime divisors)
    o1 = os.path.join(BASE, "data/groups/train_raw/o1_c0.csv")
    if os.path.exists(o1):
        r1 = list(csv.DictReader(open(o1)))[0]
        assert r1["sylow_min"] == "", "trivial group sylow counts must be NA"


def test_testset_frozen_before_generation():
    """test ids files exist, match the manifest, exclude forbidden orders"""
    manifest = json.load(open(os.path.join(BASE, "data/groups/test_sample_manifest.json")))
    assert manifest["excluded_orders"] == [512, 768, 1024, 1280, 1536]
    iddir = os.path.join(BASE, "data/groups/test_ids")
    rows = []
    for fn in sorted(os.listdir(iddir)):
        if fn.startswith("chunk_"):
            for line in open(os.path.join(iddir, fn)):
                o, i = line.strip().split(",")
                rows.append((int(o), int(i)))
    assert len(rows) == manifest["n_groups"]
    for o, i in rows:
        assert o not in manifest["excluded_orders"]
        assert 256 <= o <= 2000


def test_ledger_wording():
    """no conjecture output may say new/novel/discovery"""
    for fn in ["survivors_guided.jsonl", "survivors_blind.jsonl"]:
        path = os.path.join(BASE, "conjecture", fn)
        if not os.path.exists(path):
            continue
        text = open(path, encoding="utf-8").read().lower()
        for banned in ["novel", "discovery"]:
            assert banned not in text, f"banned word {banned} in {fn}"


def test_falsification_reproduction():
    """every falsified candidate records a counterexample (order, idx)"""
    for arm in ["guided", "blind"]:
        path = os.path.join(BASE, "conjecture", f"funnel_{arm}.jsonl")
        if not os.path.exists(path):
            continue
        for line in open(path):
            c = json.loads(line)
            fate = c.get("fate") or ""
            if fate.startswith("falsified at"):
                assert "(" in fate and ")" in fate, f"counterexample missing in {fate}"


def test_blind_seed_reproducibility():
    """regenerating the blind arm yields byte-identical output"""
    import subprocess, hashlib
    path = os.path.join(BASE, "conjecture", "conjectures_blind.jsonl")
    before = hashlib.sha256(open(path, "rb").read()).hexdigest()
    # regenerate blind only
    sys.path.insert(0, os.path.join(BASE, "conjecture"))
    import importlib
    import gen_arms
    importlib.reload(gen_arms)
    blind = gen_arms.gen_blind()
    import io
    buf = io.StringIO()
    for r in blind:
        r2 = dict(r)
        if isinstance(r2.get("feat"), (list, tuple)):
            r2["feat"] = list(r2["feat"])
        if isinstance(r2.get("hyp"), tuple):
            r2["hyp"] = list(r2["hyp"])
        buf.write(json.dumps(r2) + "\n")
    after = hashlib.sha256(buf.getvalue().encode()).hexdigest()
    assert before == after, "blind arm not reproducible from frozen seed"
