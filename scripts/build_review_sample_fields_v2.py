"""Build review/alignment_sample_fields_v2.md (Brief 7 Part D).

Same machinery as build_review_sample_fields.py but: reads the fields_v2
alignment, excludes the 40 concepts of the first sample, fresh seed.
Hash-pinned to the v2 alignment file; verdicts blank. Generated after the
v2 alignment is frozen.

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python scripts/build_review_sample_fields_v2.py [out]
"""

from __future__ import annotations

import hashlib
import json
import random
import re
import sys
from collections import defaultdict
from pathlib import Path

SEED = 20261216
ALIGNMENT = Path("data/alignment/fields_v2/alignment.jsonl")
OUT = Path("review/alignment_sample_fields_v2.md")

sys.path.insert(0, str(Path(__file__).parent))
import build_review_sample_fields as v1


def main() -> int:
    out_path = Path(sys.argv[1]) if len(sys.argv) > 1 else OUT
    # monkeypatch the v1 module's constants, then reuse its logic verbatim
    v1.ALIGNMENT = ALIGNMENT
    v1.SEED = SEED

    # first-sample exclusions
    first = Path("review/alignment_sample_fields.md").read_text(encoding="utf-8")
    excluded = set(re.findall(r"^## \d+\. `([a-z0-9_-]+)`", first, re.M))
    assert len(excluded) == 40, f"first sample should have 40 items, got {len(excluded)}"

    # patch: wrap the v1 row-pool loader to drop excluded concepts
    original_loader = v1.load_jsonl

    def filtered_loader(path):
        rows = original_loader(path)
        if "alignment" in str(path):
            rows = [r for r in rows if r.get("judson_concept_id") not in excluded]
        return rows

    v1.load_jsonl = filtered_loader
    argv_bak = sys.argv
    sys.argv = ["build_review_sample_fields.py", str(out_path)]
    try:
        v1.main()
    finally:
        sys.argv = argv_bak
        v1.load_jsonl = original_loader
    print(f"v2 sample written to {out_path} (excluded {len(excluded)} first-sample concepts)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
