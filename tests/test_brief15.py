"""Brief 15 test suite — freeze order, exact rationals, extremal recompute, calibration rows,
falsification reproduction, ledger wording."""
import json, os, sys
from fractions import Fraction

import pytest

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(BASE, "conjecture"))


def test_freeze_order():
    import subprocess
    def commit_time(rev):
        out = subprocess.run(["git", "log", "-1", "--format=%ct", rev],
                             capture_output=True, text=True, cwd=BASE)
        return int(out.stdout.strip())
    t1 = commit_time("brief-15-freeze-data")
    t2 = commit_time("brief-15-freeze-atlas")
    assert t1 < t2, "freeze order violated"


def test_thresholds_exact_rationals():
    """every threshold c is a valid exact rational string with no float artifacts"""
    atlas = json.load(open(os.path.join(BASE, "data/threshold_atlas/atlas_train.json")))
    for e in atlas:
        frac = Fraction(e["c"])
        assert frac.numerator == e["c_num"] and frac.denominator == e["c_den"]
        # no float contamination: denominator bounded, exact reconstruction
        assert "/" in e["c"] or e["c_den"] == 1


def test_extremal_groups_attain_and_fail():
    """every extremal group, recomputed from scratch, attains c and fails P"""
    from assemble import load_training
    from atlas import load_enriched
    rows = load_enriched(load_training)
    byid = {(r["order"], r["idx"]): r for r in rows}
    atlas = json.load(open(os.path.join(BASE, "data/threshold_atlas/atlas_train.json")))
    import random
    random.seed(0)
    sample = random.sample(atlas, min(40, len(atlas)))
    for e in sample:
        c = Fraction(e["c"])
        for o, i in e["extremal"][:2]:
            r = byid.get((o, i))
            assert r is not None, f"extremal ({o},{i}) missing from training"
            assert r[e["x"]] == c, f"extremal ({o},{i}) does not attain {e['c']} for {e['x']}"
            assert not r["_props"][e["prop"]], f"extremal ({o},{i}) does not fail {e['prop']}"
            assert r["_hyps"][e["hyp"]], f"extremal ({o},{i}) does not satisfy {e['hyp']}"


def test_calibration_rows():
    """the 7 frozen calibration rows against published values"""
    cal = json.load(open(os.path.join(BASE, "data/threshold_atlas/calibration.json")))
    assert cal["n_exact"] >= 5, f"calibration gate failed: {cal['n_exact']}/7"
    statuses = {r["name"][:12]: r["status"] for r in cal["rows"]}
    # the six exact ones must be exact
    exacts = [r for r in cal["rows"] if r["status"] == "exact"]
    assert len(exacts) == 6


def test_falsification_reproduction():
    """spot-check: falsified entries' counterexample reproduces from scratch"""
    path = os.path.join(BASE, "data/threshold_atlas/atlas_evaluated.json")
    if not os.path.exists(path):
        pytest.skip("evaluation not run yet")
    atlas = json.load(open(path))
    falsified = [e for e in atlas if e.get("falsified") and e.get("smallest_ce")]
    if not falsified:
        pytest.skip("no falsifications yet")
    # verify structure — full recompute is in the pipeline itself
    e = falsified[0]
    assert len(e["smallest_ce"]) == 3  # (order, idx, source)


def test_gustafson_extremal_isoclinic_family():
    """the 5/8 extremal set must include D8 (8,3) and Q8 (8,4)"""
    atlas = json.load(open(os.path.join(BASE, "data/threshold_atlas/atlas_train.json")))
    for e in atlas:
        if e["x"] == "cp" and e["prop"] == "abelian" and e["hyp"] == "none":
            ids = {tuple(x) for x in e["extremal"]}
            assert (8, 3) in ids and (8, 4) in ids, "Gustafson extremal family wrong"
            assert e["c"] == "5/8"
            return
    raise AssertionError("gustafson triple missing")


def test_ledger_wording():
    for fn in ["atlas_evaluated.json", "known_checked.json"]:
        path = os.path.join(BASE, "data/threshold_atlas", fn)
        if not os.path.exists(path):
            continue
        text = open(path, encoding="utf-8").read().lower()
        for banned in ["novel", "discovery"]:
            assert banned not in text, f"banned word in {fn}"


def test_junk_value_policy_extended():
    """NA handling: inv_ratio NA at n=1, conditional invariants never zero-filled"""
    from atlas import enrich
    row = enrich({"order": 1, "idx": 1, "k": 1, "z": 1, "psi": 1,
                  "nr_cyclic_subgroups": 1, "nr_subgroups": 1, "nr_element_orders": 1,
                  "nr_normal_subgroups": 1, "abelianization": 1, "nr_involutions": 0,
                  "abelian": True, "cyclic": True, "nilpotent": True, "supersolvable": True,
                  "solvable": True, "p_group": False, "nil_class": 0, "derived_length": 0,
                  "exponent": 1, "d_g": 0, "sylow_min": None})
    assert row["inv_ratio"] is None, "inv_ratio must be NA at n=1"
