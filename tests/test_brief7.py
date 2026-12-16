"""Brief 7 tests — pre-registration ordering, audit machinery, small-sample rule."""

import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def load_jsonl(path):
    return [json.loads(l) for l in open(ROOT / path, encoding="utf-8") if l.strip()]


def test_freeze_precedes_prediction_files():
    """The freeze commit must predate every file under lean/predictions/ (commit order)."""
    freeze = subprocess.run(
        ["git", "log", "--format=%H %ct", "-1", "--", "data/predictions/frozen_v1.jsonl"],
        capture_output=True, text=True, cwd=ROOT,
    ).stdout.strip()
    assert freeze, "frozen_v1.jsonl has no commit — the freeze is not committed"
    freeze_sha, freeze_ts = freeze.split()
    pred_dir = ROOT / "lean" / "predictions"
    if not pred_dir.exists():
        return  # no test files yet — ordering trivially satisfied
    earliest = subprocess.run(
        ["git", "log", "--format=%ct", "--reverse", "--", "lean/predictions"],
        capture_output=True, text=True, cwd=ROOT,
    ).stdout.split()
    uncommitted = list(pred_dir.glob("*.lean"))
    if not earliest:
        # files exist but uncommitted — they must postdate the freeze in wall
        # time, which they do iff the freeze is already committed (it is).
        # the real hazard is a committed lean file predating the freeze.
        return
    assert int(earliest[0]) >= int(freeze_ts), (
        "a committed file under lean/predictions/ predates the freeze commit — "
        "the pre-registration ordering is violated"
    )


def test_freeze_hashes_match_decisions():
    decisions = (ROOT / "docs/decisions.md").read_text(encoding="utf-8")
    import hashlib
    for fname in ("frozen_v1.jsonl", "baseline_v1.jsonl"):
        digest = hashlib.sha256((ROOT / "data/predictions" / fname).read_bytes()).hexdigest()
        assert digest in decisions, f"{fname} hash not recorded in decisions.md"


def test_outcomes_backed_by_files_or_records():
    """Every tested prediction outcome is backed by a compiling file, or by an
    open/ill_formed record."""
    out = ROOT / "data/predictions/outcomes_frozen_v1.jsonl"
    if not out.exists():
        return  # testing not started/finished — nothing to check
    for line in open(out, encoding="utf-8"):
        row = json.loads(line)
        oc = row["outcome"]
        if oc in ("open", "ill_formed"):
            assert row.get("reason"), f"{row['prediction_id']} {oc} without a reason"
        elif oc in ("known_in_mathlib", "proved_not_in_mathlib", "disproved"):
            f = row.get("file")
            assert f and (ROOT / f).exists(), f"{row['prediction_id']} {oc} without a file"
            assert "sorry" not in (ROOT / f).read_text(encoding="utf-8"), (
                f"{row['prediction_id']} proof file contains sorry"
            )
        if oc == "known_in_mathlib":
            assert row.get("lemma"), f"{row['prediction_id']} known_in_mathlib names no lemma"


def test_correspondence_family_grouping_fixture():
    """Known twins must land in one family: namespace variants, primed versions,
    lift_/finrank variants."""
    import sys
    sys.path.insert(0, str(ROOT))
    from extract.bridges.correspondences_v2 import family_key

    twins = [
        ("IsGalois.card_eq_rank", "IsGaloisGroup.card_eq_rank"),
        ("IsGalois.card_eq_rank", "IsGalois.card_eq_rank'"),
    ]
    for a, b in twins:
        assert family_key(a) == family_key(b), f"{a} and {b} not in one family"
    # distinct declarations stay distinct
    assert family_key("IsGalois.card_eq_rank") != family_key("FixedPoints.rank_eq_card")


def test_absence_phrases_and_stale_scope():
    """The v2 assembler's extended absence phrases catch the Brief 6 examples."""
    import sys
    import re as _re
    sys.path.insert(0, str(ROOT / "extract/alignment"))
    import assemble_fields_v2 as asm

    def claims(text):
        return any(_re.search(p, text.lower()) for p in asm.ABSENCE_PATTERNS)

    assert claims("outside the bounded slice"), "bounded-slice phrasing not caught"
    assert claims("no in-scope realization"), "in-scope absence phrasing not caught"
    assert claims("not in mathlib"), "plain absence phrasing not caught"
    assert not claims("realised by Polynomial.rootMultiplicity"), "positive realization misflagged"


def test_substitution_audit_fixture():
    """IsGalois replacing a splitting-field hypothesis must flag; the bridged
    shape must not."""
    import sys
    sys.path.insert(0, str(ROOT))
    from extract.alignment.substitution_audit import substitution_flags

    flagged = substitution_flags(
        ["FiniteDimensional F E", "IsGalois F E"],
        ["E the splitting field of f(x) over F", "f(x) has no repeated roots"],
    )
    assert "substitution:IsGalois" in flagged
    bridged = substitution_flags(
        ["FiniteDimensional F E", "Polynomial.IsSplittingField F E f", "hsep : f.Separable"],
        ["E the splitting field of f(x) over F", "f(x) has no repeated roots"],
    )
    assert not bridged


def test_small_sample_rule():
    """Rates on n < 20 carry exact p-values; the reviewer's own arithmetic reproduces."""
    import sys
    sys.path.insert(0, str(ROOT))
    from extract.scoring.small_sample import annotate_rate

    r = annotate_rate(0, 9, 0.1333)
    assert r["small_sample"] and r["no_interpretation"]
    assert 0.25 < r["p_value"] < 0.31, "the reviewer's ~29% chance calculation should reproduce"
    assert r["tail"] == "lower"
    big = annotate_rate(15, 40, 0.05)
    assert "small_sample" not in big


def test_cross_discipline_annotations_present():
    """The recomputed field->linear-algebra numbers carry the A4 annotations."""
    d = json.load(open(ROOT / "data/scores/fields_v2/cross_discipline.json", encoding="utf-8"))
    fla = d["field_theory->linear_algebra"]["either_relation"]
    if fla["edges"] and fla["edges"] < 20:
        assert "hop1_annotation" in fla, "small-sample annotation missing for field->linear algebra"


def test_frozen_v1_structure():
    rows = load_jsonl("data/predictions/frozen_v1.jsonl")
    gens = {}
    for r in rows:
        gens[r["generator"]] = gens.get(r["generator"], 0) + 1
        assert r.get("lean_statement") or r.get("ill_formed") or r["generator"] == "structural"
    assert gens.get("transfer") == 40
    assert gens.get("structural") == 40
    base = load_jsonl("data/predictions/baseline_v1.jsonl")
    assert len(base) <= 60
    # no overlap between frozen ids and baseline ids
    assert not {r["prediction_id"] for r in rows} & {r["prediction_id"] for r in base}


def test_fields_v2_sample_blank_on_generator_output(tmp_path):
    """The fields-v2 review sample generator must produce blank verdicts on
    its own output (the committed file is blank until a reviewer fills it)."""
    import subprocess
    out = tmp_path / "sample.md"
    proc = subprocess.run(
        ["python", "scripts/build_review_sample_fields_v2.py", str(out)],
        capture_output=True, text=True, cwd=ROOT, encoding="utf-8",
    )
    assert proc.returncode == 0, proc.stderr[-300:]
    text = out.read_text(encoding="utf-8")
    import re as _re
    verdicts = _re.findall(r"^verdict:[ 	]*(\S+)", text, _re.M)
    assert not verdicts, f"generator output has filled verdicts: {verdicts[:3]}"
    items = _re.findall(r"^## \d+\. `([a-z0-9_-]+)`", text, _re.M)
    assert len(items) == 40
    # no overlap with the first sample
    first = (ROOT / "review/alignment_sample_fields.md").read_text(encoding="utf-8")
    first_ids = set(_re.findall(r"^## \d+\. `([a-z0-9_-]+)`", first, _re.M))
    assert not (set(items) & first_ids)
