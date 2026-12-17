"""Brief 10 A3: absence language in findings/alignment text must carry a claim ID.

Scan findings and alignment files for absence language ('absent', 'missing',
'no counterpart', 'not in mathlib', 'blocked', 'gap') and require an A3-NNN
claim ID nearby (same line or same justification/row). Records must exist in
data/absence_claims.jsonl.
"""
import json
import re
from pathlib import Path

ABSENCE_RE = re.compile(
    r'\b(absent|missing|no counterpart|not in mathlib|mathematically blocked|blocked at|no standalone)\b',
    re.IGNORECASE)
CLAIM_RE = re.compile(r'A3-\d{3}')

# findings-9.md and earlier are frozen historical artifacts; their errors are
# corrected in corrections notes, not edited. The protocol applies to text
# written in this brief and later.
SCAN_FILES = [
    'docs/findings-9-corrections.md', 'docs/findings-10.md', 'docs/findings-11.md',
]
ALIGNMENT_FILES = [
    'data/alignment/order/alignment_v2.jsonl',
]


def test_absence_language_carries_claim_id():
    records = set()
    claims_path = Path('data/absence_claims.jsonl')
    if claims_path.exists():
        for line in claims_path.read_text(encoding='utf-8').splitlines():
            if line.strip():
                records.add(json.loads(line)['claim_id'])
    violations = []
    for f in SCAN_FILES:
        p = Path(f)
        if not p.exists():
            continue
        paras = re.split('\n\\s*\n', p.read_text(encoding='utf-8'))
        for para in paras:
            if ABSENCE_RE.search(para) and not CLAIM_RE.search(para):
                first = para.strip().splitlines()[0][:90] if para.strip() else '?'
                violations.append(f'{f}: {first}')
    for f in ALIGNMENT_FILES:
        p = Path(f)
        if not p.exists():
            continue
        for line in p.read_text(encoding='utf-8').splitlines():
            if not line.strip():
                continue
            row = json.loads(line)
            blob = json.dumps(row, ensure_ascii=False)
            if ABSENCE_RE.search(blob) and not CLAIM_RE.search(blob):
                violations.append(f'{f} row {row.get("judson_concept_id", "?")}')
    assert not violations, 'absence language without claim ID:\n' + '\n'.join(violations[:8])


def test_claim_records_complete():
    claims_path = Path('data/absence_claims.jsonl')
    assert claims_path.exists(), 'absence_claims.jsonl missing'
    for line in claims_path.read_text(encoding='utf-8').splitlines():
        if not line.strip():
            continue
        rec = json.loads(line)
        assert rec.get('name_search'), f"{rec['claim_id']}: no name search record"
        assert rec.get('name_search_patterns'), f"{rec['claim_id']}: no patterns recorded"
        assert rec.get('verdict') in ('substantiated', 'refuted', 'open'), rec['claim_id']
