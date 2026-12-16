"""Scrape docstrings for mathlib declarations from the pinned source tree.

The Brief-1 extractor exported tier (documented or not) but not the docstring
text. For retrieval we want the text. Locations in nodes.jsonl give file+line
of each declaration; the docstring is the `/-- ... -/` block immediately
before it (possibly separated by attributes like `@[simp]` or blank lines).

Output: data/mathlib/docstrings.json (node_id -> docstring), regenerable.

Usage: .venv/Scripts/python -m extract.alignment.docstrings
"""

from __future__ import annotations

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
MATHLIB_SRC = ROOT / "lean/.lake/packages/mathlib"


def load_jsonl(path: Path):
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]


def scrape_docstring(lines: list[str], decl_line: int) -> str | None:
    """lines: file lines (1-based indexing emulated); decl_line: 1-based line of the declaration."""
    idx = decl_line - 2  # 0-based index of the line before the declaration
    # skip blank lines and attribute lines (@[...]) moving upwards
    # attributes can span multiple lines; approximate: skip lines ending with ']'
    # or starting with '@', plus blank lines.
    while idx >= 0:
        stripped = lines[idx].strip()
        if stripped == "" or stripped.startswith("@") or stripped.endswith("]") and stripped.startswith("["):
            idx -= 1
            continue
        break
    if idx < 0:
        return None
    # now expect either a single-line docstring end or the end of a docstring block
    collected = []
    if lines[idx].strip().endswith("-/"):
        # scan backwards to the matching /-- opener (docstrings don't nest)
        while idx >= 0:
            line = lines[idx]
            collected.append(line)
            if "/--" in line:
                break
            idx -= 1
        else:
            return None
        if not collected or "/--" not in collected[-1]:
            return None
        text = "\n".join(reversed(collected))
        # strip the /-- and -/ markers
        text = re.sub(r"^.*?/--", "", text, count=1, flags=re.S)
        text = re.sub(r"-/\s*$", "", text, flags=re.S)
        return text.strip()
    return None


def main() -> int:
    import sys
    nodes_path = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "data/mathlib/nodes.jsonl"
    out_path = Path(sys.argv[2]) if len(sys.argv) > 2 else ROOT / "data/mathlib/docstrings.json"
    nodes = load_jsonl(nodes_path)
    file_cache: dict[str, list[str]] = {}

    def file_lines(rel: str) -> list[str] | None:
        if rel not in file_cache:
            path = MATHLIB_SRC / rel
            if not path.exists():
                file_cache[rel] = None
            else:
                file_cache[rel] = path.read_text(encoding="utf-8").splitlines()
        return file_cache[rel]

    out = {}
    misses = 0
    for node in nodes:
        loc = node.get("location") or {}
        rel = loc.get("file")
        line = loc.get("line")
        if not rel or not line:
            continue
        lines = file_lines(rel)
        if lines is None or line > len(lines):
            continue
        doc = scrape_docstring(lines, line)
        if doc:
            out[node["id"]] = doc
        elif node.get("tier") == "documented":
            misses += 1

    out_path.write_text(
        json.dumps(out, ensure_ascii=False, sort_keys=True, indent=0) + "\n", encoding="utf-8", newline="\n"
    )
    print(f"docstrings scraped: {len(out)}; documented-tier misses: {misses}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
