"""Brief 11 A6: the claims ledger. Every claim in a findings summary carries a
strength tag; overclaiming words are rejected for weakly-supported claims."""
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

TAGS = {'machine-checked', 'compiles', 'meaningful', 'above-null', 'no-null', 'paper-only', 'untested'}
# ledger v2 (brief-12 A4): 'machine-checked' is split into 'compiles' (the Lean
# is right) and 'meaningful' (non-trivial, non-cosmetic, non-degenerate, absent
# upstream). Only 'meaningful' results may be called generalisations.
OVERCLAIM_WORDS = re.compile(
    r'\b(clean|null.?result|genuine|real and dense|robust|strong evidence|confirms|establishes|established)\b',
    re.I)
WEAK_TAGS = {'no-null', 'paper-only', 'untested'}


def ledger_rows(text):
    """Parse the claims-ledger table: rows of form
    | claim text | tag | evidence |"""
    rows = []
    in_ledger = False
    for line in text.split('\n'):
        if 'claims ledger' in line.lower() or 'Claims ledger' in line:
            in_ledger = True
        if in_ledger and line.startswith('|') and line.count('|') >= 3:
            cells = [c.strip() for c in line.strip('|').split('|')]
            if len(cells) >= 2 and cells[1] in TAGS:
                rows.append({'claim': cells[0], 'tag': cells[1],
                             'evidence': cells[2] if len(cells) > 2 else ''})
    return rows


class TestClaimsLedger(unittest.TestCase):
    def test_ledger_exists_and_tags_valid(self):
        f = ROOT / 'docs/findings-11.md'
        if not f.exists():
            self.skipTest('findings-11 not written yet')
        rows = ledger_rows(f.read_text(encoding='utf-8'))
        self.assertGreaterEqual(len(rows), 3, 'claims ledger must have rows')

    def test_no_overclaim_words_on_weak_claims(self):
        f = ROOT / 'docs/findings-11.md'
        if not f.exists():
            self.skipTest('findings-11 not written yet')
        rows = ledger_rows(f.read_text(encoding='utf-8'))
        bad = []
        for r in rows:
            if r['tag'] in WEAK_TAGS and OVERCLAIM_WORDS.search(r['claim']):
                bad.append(r['claim'][:70])
        self.assertEqual([], bad)

    def test_ledger_evidence_files_exist(self):
        f = ROOT / 'docs/findings-11.md'
        if not f.exists():
            self.skipTest('findings-11 not written yet')
        rows = ledger_rows(f.read_text(encoding='utf-8'))
        missing = []
        for r in rows:
            ev = r['evidence']
            for m in re.finditer(r'`((?:data|lean|extract|docs|tests)/[^`\s]+)`', ev):
                p = ROOT / m.group(1).split(':')[0]
                if not p.exists():
                    missing.append(f"{r['claim'][:40]}: {m.group(1)}")
        self.assertEqual([], missing)


if __name__ == '__main__':
    unittest.main()


GENERALISATION_WORDS = re.compile(r'generalisations?', re.I)


def test_only_meaningful_called_generalisation():
    """Ledger v2: a row calling its result a 'generalisation' must be tagged meaningful."""
    import json
    from pathlib import Path
    for f in Path('docs').glob('findings-1[2-9]*.md'):
        rows = ledger_rows(f.read_text(encoding='utf-8'))
        bad = [r['claim'][:70] for r in rows
               if GENERALISATION_WORDS.search(r['claim']) and r['tag'] != 'meaningful']
        assert not bad, f"{f}: non-meaningful rows using 'generalisation': {bad}"
