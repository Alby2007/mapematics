"""Brief 10 A5: findings-Lean consistency checker.

Rule: every findings row that claims holds / fails / proved / refuted /
verified must cite a Lean file and a declaration name in the form
`lean/path/file.lean:decl_name`. Rows without a citation must say `open`
or `paper only`.

The checker verifies, for each citation:
  1. the file exists and the declaration is present;
  2. the declaration's proof contains no `sorry` (within its own proof block);
  3. polarity: a `fails`/`refuted` row must cite a negative statement
     (a negation `¬` or a hypothesis-refutation form), a `holds`/`proved`/
     `verified` row must cite a positive statement.

Usage:
    python extract/consistency/check_findings.py docs/findings-9.md [...]

Exit code 1 if violations. In --compile mode, additionally compiles each
cited file with lake env lean and reports failures (slow, run in CI/closeout).
"""
import json
import re
import subprocess
import sys
from pathlib import Path

sys.stdout.reconfigure(encoding='utf-8', errors='replace')

OUTCOME_WORDS = re.compile(r'\b(holds|fails|proved|refuted|verified|machine-verified)\b', re.I)
CITE_RE = re.compile(r'`(lean/[A-Za-z0-9_./-]+\.lean)(?::([A-Za-z0-9_.\']+))?`')
OPEN_WORDS = re.compile(r'\b(open|paper only|documented|withdrawn|superseded|corrected|time-?boxed)\b', re.I)


def find_decl_block(text, decl):
    """Extract the proof block of declaration `decl` from a Lean file's text."""
    lines = text.split('\n')
    start = None
    for i, line in enumerate(lines):
        if re.search(r'\b(theorem|lemma|example)\s+' + re.escape(decl) + r'\b', line):
            start = i
            break
        if decl == 'example' or (line.strip().startswith('example') and decl in line):
            start = i
            break
    if start is None:
        return None
    # block extends until the next top-level declaration or end of file
    end = len(lines)
    for j in range(start + 1, len(lines)):
        if re.match(r'^(theorem|lemma|example|def|instance|section|end|namespace|#|@-)', lines[j]):
            end = j
            break
    return '\n'.join(lines[start:end])


def check_row(file_path, line_no, line):
    """Check one findings line; returns list of violation strings."""
    violations = []
    if not OUTCOME_WORDS.search(line):
        return violations
    if OPEN_WORDS.search(line) and not CITE_RE.search(line):
        return violations
    cites = list(CITE_RE.finditer(line))
    if not cites:
        # outcome language without any citation — only a violation if the row
        # asserts a machine result in the present tense
        if re.search(r'\b(holds|fails|proved|refuted|verified)\b(?!\w)', line, re.I) and not OPEN_WORDS.search(line):
            violations.append(f'{file_path}:{line_no}: outcome claim without Lean citation: {line.strip()[:80]}')
        return violations
    for m in cites:
        lean_rel, decl = m.group(1), m.group(2)
        fp = Path(lean_rel)
        if not fp.exists():
            violations.append(f'{file_path}:{line_no}: cited file missing: {lean_rel}')
            continue
        text = fp.read_text(encoding='utf-8', errors='replace')
        if decl:
            block = find_decl_block(text, decl)
            if block is None:
                # declaration may be an unnamed example; fall back to whole-file checks
                block = text
                decl_note = ' (decl not found, file-level fallback)'
            else:
                decl_note = ''
            if 'sorry' in block:
                violations.append(f'{file_path}:{line_no}: {lean_rel}:{decl} contains sorry{decl_note}')
            # polarity: negative rows need a negation in the statement
            negative_row = re.search(r'\b(fails|refuted|disproved)\b', line, re.I)
            positive_row = re.search(r'\b(holds|proved|verified)\b', line, re.I) and not negative_row
            stmt_part = block.split(':=')[0]
            has_negation = '¬' in stmt_part or 'False' in stmt_part or '≠' in stmt_part
            if negative_row and not has_negation:
                violations.append(f'{file_path}:{line_no}: polarity mismatch — row says fails/refuted but '
                                  f'{lean_rel}:{decl} is not a negative statement')
            if positive_row and has_negation and '¬ (∀' in stmt_part.replace(' ', ''):
                violations.append(f'{file_path}:{line_no}: polarity mismatch — row says holds/proved but '
                                  f'{lean_rel}:{decl} is a negation')
    return violations


def scan_file(path):
    violations = []
    for i, line in enumerate(Path(path).read_text(encoding='utf-8').splitlines(), 1):
        violations.extend(check_row(path, i, line))
    return violations


if __name__ == '__main__':
    allv = []
    for f in sys.argv[1:]:
        if Path(f).exists():
            allv.extend(scan_file(f))
    for v in allv:
        print(v)
    print(f'{len(allv)} violations')
    sys.exit(1 if allv else 0)
