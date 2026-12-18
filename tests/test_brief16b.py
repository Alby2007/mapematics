"""Brief 16b verification tests.

Covers the two GAP verifications required by the brief:
- entry 8 (z_ratio > 1/12 => metabelian): case list, exhaustive sweep, sharpness
- entry 3 (squarefree orders_ratio > 3/4 => cyclic): exhaustive sweep, boundary
Plus outcomes_v3 consistency and sheet-v3 constraints.
"""
import csv
import json
import os
import re
from fractions import Fraction

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def _path(*parts):
    return os.path.join(ROOT, *parts)


def _read_gap_csv():
    rows = {}
    with open(_path("conjecture", "gap", "verify16b.csv"), encoding="utf-8") as f:
        for line in f:
            parts = line.rstrip("\n").split("\t")
            if len(parts) >= 2:
                rows[parts[0]] = parts[1:]
    return rows


def test_case_list_nonabelian_le11():
    rows = _read_gap_csv()
    ids = rows["nonabelian_le11"][0].split(";")
    # exactly S3 (6,1), D8 (8,3), Q8 (8,4), D10 (10,1)
    assert sorted(ids) == ["10,1", "6,1", "8,3", "8,4"]


def test_sl23_sharpness():
    rows = _read_gap_csv()
    fields = dict(p.split("=", 1) for p in rows["sl23"][0:3])
    assert fields["z"] == "2"
    assert fields["index"] == "12"
    assert rows["sl23"][2].startswith("derlen=3") or "derlen=3" in rows["sl23"]


def test_proof1_gap_sweep():
    # every group of order <= 255 with |G:Z| <= 11 is metabelian
    rows = _read_gap_csv()
    fields = dict(p.split("=", 1) for p in rows["proof1_le255"])
    assert int(fields["tested"]) > 1000
    assert fields["nonmetabelian"] == "0"
    assert fields["violations"] == ""


def test_proof2_gap_sweep():
    # every non-cyclic squarefree group of order <= 255 has ratio <= 3/4,
    # with the boundary 3/4 actually attained (sharpness)
    rows = _read_gap_csv()
    fields = dict(p.split("=", 1) for p in rows["proof2_squarefree_le255"])
    assert int(fields["total_noncyclic"]) > 100
    assert fields["above3/4"] == "0"
    assert int(fields["at3/4"]) > 0


def test_q8_not_central_quotient_le255():
    rows = _read_gap_csv()
    val = rows["q8_capability"][0]
    assert val.endswith("=0") or val == "0" or "=0" in val


def _factor(n):
    fs = {}
    x, p = n, 2
    while p * p <= x:
        while x % p == 0:
            fs[p] = fs.get(p, 0) + 1
            x //= p
        p += 1
    if x > 1:
        fs[x] = fs.get(x, 0) + 1
    return fs


def test_data_tables_both_proofs():
    # independent reproduction of the data-table verification
    checked8 = fail8 = checked3 = fail3 = 0
    for path in (_path("data", "groups", "train_table.csv"),
                 _path("data", "groups", "test_table.csv")):
        with open(path, encoding="utf-8", errors="replace") as f:
            for row in csv.DictReader(f):
                try:
                    n = int(row["order"])
                    z = int(row["z"])
                    dl = int(row["derived_length"])
                    nord = int(row["nr_element_orders"])
                except (ValueError, TypeError):
                    continue
                if n < 2:
                    continue
                # proof 1
                if z >= 1 and n % z == 0 and n / z <= 11:
                    checked8 += 1
                    if dl > 2:
                        fail8 += 1
                # proof 2
                fs = _factor(n)
                if all(v == 1 for v in fs.values()):
                    tau = 2 ** len(fs)
                    if nord != tau:  # non-cyclic
                        checked3 += 1
                        if Fraction(nord, tau) > Fraction(3, 4):
                            fail3 += 1
    assert checked8 > 4000 and fail8 == 0
    assert checked3 > 1000 and fail3 == 0


def test_outcomes_v3_relabels():
    out = json.load(open(_path("data", "threshold_atlas", "outcomes_v3.json")))
    st = {(s["x"], s["prop"], s["c"], s["hyp"]): s["v2"]["outcome"] for s in out["statements"]}
    # entries 1, 3, 8 implied
    assert st[("cp", "nil_class_le2", "5/21", "odd_order")] == "implied"
    assert st[("cp", "nil_class_le2", "5/21", "smallest_prime_3")] == "implied"
    assert st[("orders_ratio", "cyclic", "3/4", "squarefree")] == "implied"
    assert st[("z_ratio", "metabelian", "1/12", "none")] == "implied"
    # entry 5 stays open (narrowed, not resolved)
    assert st[("psi_ratio", "nilpotent", "85/301", "odd_order")] == "needs_review"
    # narrowing annotation present
    assert any("85/301" in a.get("family", "") for a in out.get("annotations_16b", []))
    # v2 file itself untouched (invariant of the ground rules)
    v2 = json.load(open(_path("data", "threshold_atlas", "outcomes_v2.json")))
    st2 = {(s["x"], s["prop"], s["c"], s["hyp"]): s["v2"]["outcome"] for s in v2["statements"]}
    assert st2[("cp", "nil_class_le2", "5/21", "odd_order")] == "needs_review"


def test_sheet_v3_constraints():
    text = open(_path("conjecture", "candidates_for_review_v3.md"), encoding="utf-8").read()
    # no novelty wording as a claim (negated/quoted uses in the header disclaimer are fine)
    body = text.split("## Method in one paragraph", 1)[1]
    assert "novel" not in body.lower()
    assert "discover" not in body.lower()
    # five surviving entries
    entries = re.findall(r"^### \d\.", text, flags=re.M)
    assert len(entries) == 5
    # each entry carries literature and data/family evidence
    for sec in re.split(r"^### ", text, flags=re.M)[1:6]:
        assert "literature" in sec.lower()
        assert "extremal" in sec.lower()
    # appendix present with the resolutions
    assert "Das–Nath" in text or "Das-Nath" in text
    assert "proofs_16b.md" in text
    assert "1905.12291" in text
