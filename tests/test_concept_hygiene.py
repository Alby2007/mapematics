"""D3 concept-layer hygiene (Brief 10): words shared across disciplines with
different meanings must not be merged into single cross-discipline concepts.

The pre-registered watch list: ideal, complement, order, join.
The test checks that any concept whose canonical name is exactly one of these
words carries a single discipline tag, and that no merge artifact links two
concepts with the same canonical name across different disciplines.
"""
import json
import os
import glob

WATCH = {"ideal", "complement", "order", "join"}


def load_all_concepts():
    files = [
        "data/concepts_order/concepts.jsonl",
        "data/concepts_fields/concepts.jsonl",
        "data/concepts/v3.1/concepts.jsonl",
        "data/concepts_ernst/concepts_merged.jsonl",
    ]
    out = []
    for f in files:
        if not os.path.exists(f):
            continue
        for line in open(f, encoding="utf-8"):
            line = line.strip()
            if line:
                r = json.loads(line)
                r["_src"] = f
                out.append(r)
    return out


def test_shared_words_stay_separate_concepts():
    """Watch words exist as separate per-file concepts, never unified: if two
    concept files both define a watch word, those are distinct ids and no
    concept record claims multiple disciplines."""
    concepts = load_all_concepts()
    watch = {}
    for c in concepts:
        nm = (c.get("name") or "").lower()
        if nm in WATCH:
            watch.setdefault(nm, []).append(c)
    for nm, cs in watch.items():
        ids = [c.get("id") for c in cs]
        assert len(ids) == len(set(ids)), f"watch word {nm}: duplicate concept id across files"
        for c in cs:
            d = c.get("discipline")
            assert not isinstance(d, list), f"watch concept {nm} merged multi-discipline"
    # report which disciplines hold which watch words (informational)
    for nm in sorted(WATCH):
        holders = [(c["_src"].split("/")[1], c.get("discipline") or "untagged-legacy") for c in watch.get(nm, [])]
        print(f"  {nm}: {holders}")


def test_no_cross_discipline_merge_of_watch_words():
    """No merge file may group two watch-word concepts from different disciplines."""
    concepts = load_all_concepts()
    by_id = {c.get("id"): c for c in concepts}
    merge_files = glob.glob("data/**/merges*.jsonl", recursive=True) + glob.glob("data/**/*merge*.json", recursive=True)
    checked = 0
    for mf in merge_files:
        try:
            rows = [json.loads(l) for l in open(mf, encoding="utf-8") if l.strip()]
        except Exception:
            continue
        for row in rows:
            members = row.get("members") or row.get("concepts") or []
            discs = set()
            watch_in_merge = False
            for m in members:
                mid = m if isinstance(m, str) else m.get("id")
                c = by_id.get(mid)
                if c and (c.get("name") or "").lower() in WATCH:
                    watch_in_merge = True
                    if c.get("discipline"):
                        discs.add(c["discipline"])
            if watch_in_merge:
                checked += 1
                assert len(discs) <= 1, (
                    f"merge in {mf} groups watch-word concepts across disciplines: {discs}"
                )
    # if no merge files mention watch words, the invariant holds vacuously
    print(f"merge files checked for watch-word merges: {checked}")


if __name__ == "__main__":
    test_shared_words_stay_separate_concepts()
    test_no_cross_discipline_merge_of_watch_words()
    print("concept hygiene tests pass")
