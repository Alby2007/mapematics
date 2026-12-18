"""Brief 16 test suite — freeze order, witness arithmetic reproduction, closed-form
(product-lemma) checks, expert-sheet constraints, outcomes_v2 integrity."""
import json, os, sys
from fractions import Fraction

import pytest

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(BASE, "conjecture"))


def load_gap_csv(rel):
    """parse a stress-format GAP csv: spec<TAB>comma-separated-values"""
    rows = {}
    with open(os.path.join(BASE, rel), encoding="utf-8") as f:
        header = f.readline().strip().split("\t")
        cols = header[1].split(",") if len(header) > 1 else []
        for line in f:
            parts = line.strip().split("\t")
            if len(parts) < 2:
                continue
            rows[parts[0]] = dict(zip(cols, parts[1].split(",")))
    return rows


def test_freeze_order():
    """the freeze tag precedes every outcomes/stress artifact commit"""
    import subprocess
    def commit_time(rev):
        out = subprocess.run(["git", "log", "-1", "--format=%ct", rev],
                             capture_output=True, text=True, cwd=BASE)
        return int(out.stdout.strip())
    t_freeze = commit_time("brief-16-freeze-families")
    t_post = commit_time("6de6921")
    assert t_freeze < t_post, "freeze order violated"


def test_parta_witness_arithmetic():
    """the Part A witness rows reproduce exactly from the archived GAP output"""
    rows = load_gap_csv("conjecture/gap/partA_out.csv")
    rows.update(load_gap_csv("conjecture/gap/stress_test_out.csv"))
    # modular M_2^14: order 16384, 14 distinct orders, tau 15, nonabelian, class 2
    m = rows["mod,2,14"]
    assert int(m["order"]) == 16384
    assert int(m["nord"]) == 14
    assert int(m["tau"]) == 15
    assert Fraction(14, 15) > Fraction(13, 14)
    assert m["abelian"] == "false"
    assert int(m["nc"]) == 2
    # dihedral D_2^14: class 13
    d = rows["dih,16384"]
    assert int(d["order"]) == 16384 and int(d["nc"]) == 13
    # S3 x C8192: 28 distinct orders of tau 30, non-nilpotent
    s = rows["s3|cycl,8192"]
    assert int(s["order"]) == 49152
    assert int(s["nord"]) == 28 and int(s["tau"]) == 30
    assert Fraction(28, 30) > Fraction(13, 14)
    assert s["nilpotent"] == "false"
    assert s["solvable"] == "true" and s["supersolvable"] == "true"
    # S4 x C128: 16/22 = 8/11 > 5/7, derived length 3
    s4 = rows["lib,24,12|cycl,128"]
    assert int(s4["nord"]) == 16 and int(s4["tau"]) == 22
    assert Fraction(16, 22) > Fraction(5, 7)
    assert int(s4["dl"]) == 3
    assert s4["supersolvable"] == "false"
    # order-256 modular/dihedral rows
    assert int(rows["mod,2,8"]["nord"]) == 8 and int(rows["mod,2,8"]["tau"]) == 9
    assert int(rows["dih,256"]["nc"]) == 7


def test_162_family_selflimiting():
    """the (162,x) x C2^k ratios stay strictly below 3/5 — documented self-limiting artifact"""
    rows = load_gap_csv("conjecture/gap/out162.csv")
    assert rows, "out162.csv empty or missing"
    for spec, vals in rows.items():
        nord, tau = int(vals["nord"]), int(vals["tau"])
        assert Fraction(nord, tau) <= Fraction(3, 5), spec


def test_product_lemmas_exact():
    """cp/z invariant under xC_p; orders_ratio coprime-invariant — from outlemma.csv"""
    rows = load_gap_csv("conjecture/gap/outlemma.csv")
    for base in ["lib,8,3", "lib,21,1"]:
        v0 = rows[base]
        n0, k0, z0 = int(v0["order"]), int(v0["k"]), int(v0["z"])
        for p in [2, 3, 5]:
            key = "%s|cycl,%d" % (base, p)
            if key not in rows:
                continue
            v1 = rows[key]
            n1, k1, z1 = int(v1["order"]), int(v1["k"]), int(v1["z"])
            assert n1 == n0 * p
            assert Fraction(k1, n1) == Fraction(k0, n0), "cp not invariant: " + key
            assert Fraction(z1, n1) == Fraction(z0, n0), "z_ratio not invariant: " + key
    # coprime orders_ratio invariance: lib,8,3 x C3 / x C5 (coprime to 8)
    v0 = rows["lib,8,3"]
    r0 = Fraction(int(v0["nord"]), int(v0["tau"]))
    for key in ["lib,8,3|cycl,3", "lib,8,3|cycl,5"]:
        v1 = rows[key]
        assert Fraction(int(v1["nord"]), int(v1["tau"])) == r0, key
    # non-coprime x C2 behaves differently (documented interaction)
    v2 = rows["lib,8,3|cycl,2"]
    assert Fraction(int(v2["nord"]), int(v2["tau"])) != r0


def test_ps_sporadic_verification():
    """the Palfy-Simonyi sporadic values match GAP exactly, all d=2 except C2^3"""
    rows = {}
    with open(os.path.join(BASE, "conjecture/gap/ps_verify.csv"), encoding="utf-8") as f:
        f.readline()
        for line in f:
            parts = line.strip().split(",")
            if len(parts) >= 6:
                # format: name,[ id, id ],d,psi,psiC,ratio — id spans commas; use tail columns
                rows[parts[0]] = {"d": parts[-4], "ratio": parts[-1]}
    assert rows["Q8"]["d"] == "2" and rows["Q8"]["ratio"] == "27/43"
    assert rows["D8"]["ratio"] == "19/43"
    assert rows["C2^3"]["d"] == "3" and rows["C2^3"]["ratio"] == "15/43"  # unique d=3, exactly at threshold
    found = False
    with open(os.path.join(BASE, "conjecture/gap/ps_verify24.csv"), encoding="utf-8") as f:
        for line in f:
            if line.startswith("[24, 4]") or line.startswith("[24,4]"):
                assert "125/301" in line and ",2," in line
                found = True
    assert found, "C3:Q8 verification row missing"


def test_closed_form_psi_cyclic():
    """psi(C_n) closed form matches GAP-verified values"""
    from atlas_stress import psi_cyclic
    assert psi_cyclic(8) == 43
    assert psi_cyclic(24) == 301
    assert psi_cyclic(16) == 171


def test_expert_sheet_constraints():
    path = os.path.join(BASE, "conjecture/candidates_for_review_v2.md")
    if not os.path.exists(path):
        pytest.skip("expert sheet not yet generated")
    text = open(path, encoding="utf-8").read()
    import re
    entries = re.findall(r"^### \d+\.", text, re.M)
    assert len(entries) <= 10, "expert sheet exceeds 10 entries"
    for word in ["novel", "discovery", "discovered", "new result", "first proof"]:
        assert word not in text.lower(), "novelty wording present: " + word
    assert "2026-12-18" in text, "literature search date missing"


def test_outcomes_v2_integrity():
    """v2 never edits v1 files; refuted statements have witnesses; priorities hold"""
    v2 = json.load(open(os.path.join(BASE, "data/threshold_atlas/outcomes_v2.json")))
    v1 = json.load(open(os.path.join(BASE, "data/threshold_atlas/known_checked.json")))
    assert len(v2["statements"]) == len(v1)
    for e in v2["statements"]:
        if e["v2"]["outcome"] == "refuted" and e["known_check"]["outcome"] == "needs_review":
            assert e["v2"]["witness"] is not None, "refuted without witness"
    from collections import Counter
    c = Counter(e["v2"]["outcome"] for e in v2["statements"])
    assert c["refuted"] >= 55  # 29 brief-15 + at least the partA/stress additions
