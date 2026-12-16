"""Emit the frozen dictionary artifact: verified entries in canonical order."""
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "extract" / "predictions_v2"))
from translation_maps import ENTRIES

OUT = ROOT / "data/predictions_v2/dictionary.jsonl"


def main():
    rows = []
    for e in sorted(ENTRIES, key=lambda x: (x["tier"], x["pair_id"])):
        row = dict(e)
        rows.append(row)
    with open(OUT, "w", encoding="utf-8", newline="\n") as f:
        for row in rows:
            f.write(json.dumps(row, sort_keys=True) + "\n")
    digest = hashlib.sha256(OUT.read_bytes()).hexdigest()
    print(f"wrote {OUT}: {len(rows)} pairs")
    print(f"sha256 {digest}")


if __name__ == "__main__":
    main()
