"""Brief 16c verification tests: the nsub refutation, the grow-series stress
results, outcomes_v4 consistency, and sheet-v4 constraints."""
import json
import os
import re
from fractions import Fraction

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def _path(*parts):
    return os.path.join(ROOT, *parts)


def test_nsub_family_formula_matches_gap():
    # verify_nsub16c.csv: for k=3..8 the measured ratio equals (2k+1)/(2k+4) exactly
    rows = [l for l in open(_path("conjecture", "gap", "verify_nsub16c.csv"),
                            encoding="utf-8") if l.strip()]
    assert len(rows) >= 6
    for line in rows:
        fields = dict(p.split("=", 1) for p in line.rstrip("\n").split("\t")[1:])
        assert fields["match"] == "true"
        assert fields["nilpotent"] == "false"
    # the k=7 refutation witness specifically: order 384, ratio 15/18, library id (384,1)
    k7 = [l for l in rows if "\tk=7\t" in l][0]
    fields = dict(p.split("=", 1) for p in k7.rstrip("\n").split("\t")[1:])
    assert fields["order"] == "384"
    assert fields["ratio"] == "15/18"
    assert fields["id"] == "384,1"
    assert Fraction(15, 18) > Fraction(13, 16)


def test_nsub_witness_properties():
    rows = [l for l in open(_path("conjecture", "gap", "verify_nsub16c_props.csv"),
                            encoding="utf-8") if l.strip()]
    assert rows
    for line in rows:
        fields = dict(p.split("=", 1) for p in line.rstrip("\n").split("\t")[1:])
        # the family is solvable/supersolvable/metabelian with non-normal Sylow-2 —
        # exactly the combination deciding which rows it refutes
        assert fields["solvable"] == "true"
        assert fields["supersolvable"] == "true"
        assert fields["derlen"] == "2"
        assert fields["syl2_normal"] == "false"
        assert fields["nilpotent"] == "false"
        assert fields["abelian"] == "false"


def test_grow_series_validation_column():
    # the S14a members in out_grow16c.csv confirm the formula for k=3..11
    # (order 12288 exceeds the lattice cap and is excluded, documented)
    sys_path_backup = list(os.sys.path)
    os.sys.path.insert(0, _path("conjecture"))
    try:
        from atlas_stress import parse_member
    finally:
        os.sys.path[:] = sys_path_backup
    members = []
    for line in open(_path("data", "threshold_atlas", "stress_raw", "out_grow16c.csv"),
                     encoding="utf-8", errors="replace").read().splitlines()[1:]:
        if line.strip():
            m = parse_member(line)
            if m:
                members.append(m)
    a_members = [m for m in members if m["spec"].split(",")[1] == "3"]
    matched = 0
    for m in a_members:
        k = (m["order"] // 3).bit_length() - 1
        iv = m["iv"]
        if iv["nsub"] in (-1, "-1"):
            continue  # lattice cap — documented exclusion
        assert Fraction(iv["nnorm"], iv["nsub"]) == Fraction(2 * k + 1, 2 * k + 4)
        matched += 1
    assert matched >= 9  # k = 3..11


def test_grow_psi_suprema_below_threshold():
    # the q²-case growth families for the psi 85/301 entry never exceed the
    # threshold while non-nilpotent; supremum is the extremal itself
    os.sys.path.insert(0, _path("conjecture"))
    try:
        from atlas_stress import parse_member, psi_cyclic
    finally:
        os.sys.path.pop(0)
    c85 = Fraction(85, 301)
    members = []
    for line in open(_path("data", "threshold_atlas", "stress_raw", "out_grow16c.csv"),
                     encoding="utf-8", errors="replace").read().splitlines()[1:]:
        if line.strip():
            m = parse_member(line)
            if m:
                members.append(m)
    worst = Fraction(0)
    for m in members:
        if m["spec"].split(",")[1] == "3":
            continue
        if m["order"] % 9 != 0:
            continue  # not in the q² case
        assert not m["props"]["nilpotent"]
        psir = Fraction(m["iv"]["psi"], psi_cyclic(m["order"]))
        assert psir < c85, f"refutation found?? {m['spec']}"
        worst = max(worst, psir)
    # supremum is the extremal value 679/2623
    assert worst == Fraction(679, 2623)


def test_outcomes_v4_relabels():
    out = json.load(open(_path("data", "threshold_atlas", "outcomes_v4.json")))
    st = {(s["x"], s["prop"], s["c"], s["hyp"]): s["v2"]["outcome"] for s in out["statements"]}
    # the 12 refuted rows
    for hyp in ("none", "even_order", "smallest_prime_2", "solvable", "supersolvable"):
        assert st[("nsub_ratio", "nilpotent", "13/16", hyp)] == "refuted"
        assert st[("nsub_ratio", "nil_class_le2", "13/16", hyp)] == "refuted"
    for hyp in ("even_order", "smallest_prime_2"):
        assert st[("nsub_ratio", "normal_sylow_min", "13/16", hyp)] == "refuted"
    # protected rows survive
    assert st[("nsub_ratio", "nilpotent", "5/8", "cubefree")] == "needs_review"
    assert st[("nsub_ratio", "nil_class_le2", "2/3", "p_group")] == "needs_review"
    # v3 untouched
    v3 = json.load(open(_path("data", "threshold_atlas", "outcomes_v3.json")))
    st3 = {(s["x"], s["prop"], s["c"], s["hyp"]): s["v2"]["outcome"] for s in v3["statements"]}
    assert st3[("nsub_ratio", "nilpotent", "13/16", "none")] == "needs_review"


def test_sheet_v4_constraints():
    text = open(_path("conjecture", "candidates_for_review_v4.md"), encoding="utf-8").read()
    entries = re.findall(r"^### \d\.", text, flags=re.M)
    assert len(entries) == 4
    # nsub entry absent from the candidates, present in the appendix as refuted
    body = text.split("## Appendix A", 1)[0]
    assert "nsub_ratio > 13/16" not in body
    appendix = text.split("## Appendix A", 1)[1]
    assert "refuted" in appendix
    # no novelty claims in the body
    assert "novel" not in body.lower()
    # growth stress reported for every entry
    for sec in re.split(r"^### ", text, flags=re.M)[1:5]:
        assert "growth" in sec.lower()
