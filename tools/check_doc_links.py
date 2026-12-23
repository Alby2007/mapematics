#!/usr/bin/env python3
"""Check that relative links and cited repository paths resolve.

Scans README.md, docs/*.md and lean/PsiQ2/ARCHITECTURE.md (standard library
only) for

* Markdown links ``[text](target)`` whose target is not a URL or a pure
  anchor: the target, without any ``#anchor`` or ``:line`` suffix, must name
  an existing file or directory, resolved against the citing file's folder
  and, failing that, the repository root;
* backticked repository paths such as ``lean/PsiQ2/check.sh`` or
  ``docs/STATUS.md``: a backticked token that contains a ``/`` and ends in a
  known file extension (or ``/``) must exist, resolved the same way, and
  also against ``lean/`` (Lean module paths are cited from there).

Backticked paths under ``tmp/``, ``.lake/``, ``data/`` or ``~`` are not
checked: those are machine-local or large regenerable outputs mirrored
outside git (see ``data/MANIFEST.md``). Tokens containing ``*``, ``<``,
``{``, ``$`` or spaces are patterns, not paths, and are skipped.

Usage, from the repository root::

    python3 tools/check_doc_links.py            # all scanned files
    python3 tools/check_doc_links.py FILE ...   # only these files

Exit status 0 when everything resolves, 1 otherwise; each broken reference
is printed as ``file:line: target``.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

LINK = re.compile(r"\[[^\]]*\]\(([^)\s]+)(?:\s+\"[^\"]*\")?\)")
TICK = re.compile(r"`([^`\n]+)`")
EXTS = (
    ".md", ".lean", ".py", ".sh", ".txt", ".json", ".js", ".docx", ".csv",
    ".toml", ".ini", ".yaml", ".yml", ".g", ".gap", ".jsonl", ".pdf",
)
SKIP_PREFIXES = ("tmp/", ".lake/", "data/", "~", "/", "http", "../.tools")
PATTERN_CHARS = set("*<>{}$ |")

# References that are known not to resolve in this repository, each with the
# reason. They are reported once here instead of on every run.
KNOWN = {
    # mathlib's own documentation files, cited by their path in mathlib.
    ("docs/decisions.md", "docs/undergrad.yaml"): "mathlib file",
    ("docs/decisions.md", "docs/overview.yaml"): "mathlib file",
    ("docs/schema.md", "docs/undergrad.yaml"): "mathlib file",
    ("docs/schema.md", "docs/overview.yaml"): "mathlib file",
    # Paths inside the external LeanPool repository the Brief 46 audit read.
    ("docs/sg_extern_linear_sieve.md", "General/LemmaOne.lean"): "external repository",
    ("docs/sg_extern_linear_sieve.md", "scripts/CheckAxioms.lean"): "external repository",
    # Frozen document citing a test file that never existed; the test is
    # tests/test_source_rules.py. Recorded in docs/corrections.md (Brief 68).
    ("docs/findings-10.md", "tests/test_source_exclusion.py"): "frozen; corrections.md",
}


def default_files() -> list[Path]:
    files = [ROOT / "README.md", ROOT / "lean" / "PsiQ2" / "ARCHITECTURE.md"]
    files += sorted((ROOT / "docs").glob("*.md"))
    return [f for f in files if f.exists()]


def strip_suffix(target: str) -> str:
    target = target.split("#", 1)[0]
    target = re.sub(r":\d+(-\d+)?$", "", target)
    return target


def resolves(target: str, citing: Path, extra_bases: tuple[Path, ...] = ()) -> bool:
    bases = (citing.parent, ROOT) + extra_bases
    return any((base / target).exists() for base in bases)


IN_REPO_BASES = (ROOT, ROOT / "lean", ROOT / "lean" / "PsiQ2")


def claims_repo(tok: str) -> bool:
    """A path whose first component is a directory of this repository (at the
    root, under ``lean/`` or under ``lean/PsiQ2/``) claims to be in the
    repository; anything else (mathlib's ``Mathlib/...``, an external
    project's folders) is an external reference and is not checked."""
    first = tok.split("/", 1)[0]
    return bool(first) and any((b / first).is_dir() for b in IN_REPO_BASES)


def is_path_token(tok: str) -> bool:
    if "/" not in tok or PATTERN_CHARS & set(tok) or "..." in tok:
        return False
    if tok.startswith(SKIP_PREFIXES) or "://" in tok:
        return False
    core = strip_suffix(tok)
    if not (core.endswith(EXTS) or core.endswith("/")):
        return False
    return claims_repo(core)


def check_file(path: Path) -> list[str]:
    problems: list[str] = []
    in_fence = False
    rel = path.relative_to(ROOT).as_posix()
    for lineno, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if line.lstrip().startswith("```"):
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        for m in LINK.finditer(line):
            target = m.group(1)
            if target.startswith(("#", "mailto:")) or "://" in target:
                continue
            core = strip_suffix(target).replace("%20", " ")
            if core and not resolves(core, path):
                problems.append(f"{rel}:{lineno}: {target}")
        for m in TICK.finditer(line):
            tok = m.group(1).strip()
            if not is_path_token(tok):
                continue
            core = strip_suffix(tok)
            if (rel, core) in KNOWN:
                continue
            if not resolves(core, path, IN_REPO_BASES[1:]):
                problems.append(f"{rel}:{lineno}: `{tok}`")
    return problems


def main(argv: list[str]) -> int:
    files = [Path(a).resolve() for a in argv] if argv else default_files()
    problems: list[str] = []
    for f in files:
        problems += check_file(f)
    for p in problems:
        print(p)
    print(f"{len(problems)} broken reference(s) in {len(files)} file(s)")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
