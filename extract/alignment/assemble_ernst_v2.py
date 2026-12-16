"""Brief 6 A2: assemble the Ernst mathlib alignment v2.

Applies ernst_v2_fixes.py on top of the v1 alignment (never mutating v1),
attaches coverage notes from coverage_ernst.yaml, and enforces:
  1. coverage enforcement: exact/reformulated/more_general rows may not have
     unrealized claims; any null claim caps the label at partial.
  2. no placeholder text in any justification (check/TODO/at assembly/
     verify/FIXME patterns).
  3. every realization node exists in the pinned mathlib scope.
  4. every non-none result-kind row carries a coverage entry.

Writes data/alignment/ernst_v2/alignment.jsonl + report.json.
"""
import json
import os
import re
import sys

import yaml

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ernst_v2_fixes import FIXES, DOWNGRADES, JUSTIFICATION_REWRITES
from check_specs_ernst import CHECK_STATUS, HYPOTHESIS_AUDIT

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def load_jsonl(path):
    with open(path, encoding='utf-8') as f:
        return [json.loads(line) for line in f if line.strip()]


PLACEHOLDER_PATTERNS = [
    re.compile(r'\bcheck\b', re.I),
    re.compile(r'TODO', re.I),
    re.compile(r'at assembly', re.I),
    re.compile(r'\bverify\b', re.I),
    re.compile(r'FIXME', re.I),
    re.compile(r'\bconfirm\b', re.I),
    re.compile(r'exact mathlib name', re.I),
]

LABEL_ORDER = ['none', 'partial', 'more_specific', 'reformulated', 'more_general', 'exact']
FULL_LABELS = {'exact', 'reformulated', 'more_general'}


def main():
    v1 = load_jsonl(os.path.join(ROOT, 'data/alignment/ernst/alignment.jsonl'))
    concepts = {c['id']: c for c in load_jsonl(os.path.join(ROOT, 'data/concepts_ernst/ernst_concepts.jsonl'))}
    nodes = {n['id'] for n in load_jsonl(os.path.join(ROOT, 'data/mathlib_rings3/nodes.jsonl'))}
    cov = yaml.safe_load(open(os.path.join(ROOT, 'extract/alignment/coverage_ernst.yaml'), encoding='utf-8'))

    violations = []
    out_rows = []
    stats = {'fixed': 0, 'downgraded': 0, 'unchanged': 0, 'none_count': 0}

    for row in v1:
        row = dict(row)
        cid = row['judson_concept_id']
        if cid in FIXES:
            reals, label, conf, just = FIXES[cid]
            row['mathlib_realizations'] = [{'node_id': r, 'confidence': 'definitional'} for r in reals]
            row['label'] = label
            row['confidence'] = conf
            row['justification'] = just
            stats['fixed'] += 1
        elif cid in DOWNGRADES:
            label, note = DOWNGRADES[cid]
            if row['label'] not in ('none', 'partial'):
                row['label'] = label
                if cid in JUSTIFICATION_REWRITES:
                    row['justification'] = JUSTIFICATION_REWRITES[cid]
                else:
                    row['justification'] = (row.get('justification', '').split('.')[0] + '. ' + note).strip()
                stats['downgraded'] += 1
        elif cid in JUSTIFICATION_REWRITES:
            row['justification'] = JUSTIFICATION_REWRITES[cid]
            stats['unchanged'] += 1
        else:
            stats['unchanged'] += 1

        kind = concepts.get(cid, {}).get('kind', '?')
        aligned = row['label'] != 'none'
        if aligned and kind == 'result':
            entry = cov.get(cid)
            if entry is None:
                violations.append(f'{cid}: result-kind aligned row missing coverage entry')
            else:
                claims = entry['claims']
                nulls = sum(1 for c in claims if c['realization'] is None)
                if nulls == len(claims) and row['label'] != 'none':
                    violations.append(f'{cid}: all claims unrealized but label {row["label"]} (should be none)')
                elif nulls > 0 and row['label'] not in ('none', 'partial'):
                    violations.append(f'{cid}: {nulls}/{len(claims)} claims unrealized but label {row["label"]} (cap: partial)')
                elif nulls == 0 and row['label'] in ('none', 'partial') and row['label'] == 'none':
                    pass  # none is always allowed conservatively
                # attach coverage
                row['coverage'] = entry

        # placeholder check on all rows
        just = row.get('justification') or ''
        for pat in PLACEHOLDER_PATTERNS:
            if pat.search(just):
                violations.append(f'{cid}: placeholder text in justification ({pat.pattern!r}): {just[:110]}')
                break

        # node existence
        for m in row.get('mathlib_realizations', []):
            if m['node_id'] not in nodes:
                violations.append(f'{cid}: realization {m["node_id"]} not in mathlib scope')

        # Brief 6 A3: audited full/partial lean vocabulary (replaces v1's
        # plain 'verified').
        if cid in CHECK_STATUS:
            row['lean_verified'] = CHECK_STATUS[cid]
            row['hypothesis_audit'] = HYPOTHESIS_AUDIT[cid]
        elif row.get('lean_verified') == 'verified':
            violations.append(f'{cid}: plain-verified status with no audit entry')

        if row['label'] == 'none':
            stats['none_count'] += 1
        out_rows.append(row)

    # label distribution
    dist = {}
    for r in out_rows:
        dist[r['label']] = dist.get(r['label'], 0) + 1

    outdir = os.path.join(ROOT, 'data/alignment/ernst_v2')
    os.makedirs(outdir, exist_ok=True)
    if violations:
        print(f'VIOLATIONS ({len(violations)}):')
        for v in violations[:60]:
            print(' ', v)
        sys.exit(1)

    with open(os.path.join(outdir, 'alignment.jsonl'), 'w', encoding='utf-8', newline='\n') as f:
        for r in out_rows:
            f.write(json.dumps(r, ensure_ascii=False) + '\n')
    report = {'total_rows': len(out_rows), 'label_distribution': dist, 'stats': stats}
    with open(os.path.join(outdir, 'report.json'), 'w', encoding='utf-8', newline='\n') as f:
        json.dump(report, f, indent=2)
    print('wrote ernst alignment v2:', len(out_rows), 'rows')
    print('labels:', dist)
    print('stats:', stats)


if __name__ == '__main__':
    main()
