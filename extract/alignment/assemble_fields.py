"""Assemble the field-theory/linear-algebra mathlib alignment v1 (Brief 6 Part B).

Builds rows from fields_defs_table.DEFS + fields_results_table.RESULTS plus
blanket none rows for worked examples, attaches coverage_fields.yaml notes,
and enforces the current rules:
  1. coverage enforcement: exact/reformulated/more_general rows may not have
     unrealized claims; any null claim caps the label at partial.
  2. no placeholder text in any justification.
  3. every realization node exists in the pinned mathlib_fields1 scope.
  4. every non-none result-kind row carries a coverage entry.

Writes data/alignment/fields_v1/alignment.jsonl + report.json.
"""
import json
import os
import re
import sys

import yaml

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fields_defs_table import DEFS
from fields_results_table import RESULTS
from check_specs_fields import CHECK_STATUS, HYPOTHESIS_AUDIT, NOT_FORMALISED

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

PLACEHOLDER_PATTERNS = [
    re.compile(r'\bcheck\b', re.I),
    re.compile(r'TODO', re.I),
    re.compile(r'at assembly', re.I),
    re.compile(r'\bverify\b', re.I),
    re.compile(r'FIXME', re.I),
    re.compile(r'\bconfirm\b', re.I),
    re.compile(r'exact mathlib name', re.I),
]

FULL_LABELS = {'exact', 'reformulated', 'more_general'}


def load_jsonl(path):
    with open(path, encoding='utf-8') as f:
        return [json.loads(line) for line in f if line.strip()]


def main():
    concepts = {c['id']: c for c in load_jsonl(os.path.join(ROOT, 'data/concepts_fields/judson_concepts.jsonl'))}
    nodes = {n['id'] for n in load_jsonl(os.path.join(ROOT, 'data/mathlib_fields1/nodes.jsonl'))}
    cov = yaml.safe_load(open(os.path.join(ROOT, 'extract/alignment/coverage_fields.yaml'), encoding='utf-8'))

    tables = dict(DEFS)
    tables.update(RESULTS)

    new_ids = {cid for cid, c in concepts.items()
               if c.get('discipline') in ('field_theory', 'linear_algebra')}

    violations = []
    rows = []
    for cid, entry in sorted(tables.items()):
        if cid not in new_ids:
            violations.append(f'{cid}: table entry not a field/linear-algebra concept')
            continue
        label, conf, realizations, justification = entry[:4]
        mismatches = entry[4] if len(entry) > 4 else None
        reals = []
        for nid, role in realizations:
            if nid not in nodes:
                violations.append(f'{cid}: realization {nid} not in mathlib scope')
                continue
            reals.append({'source': 'mathlib', 'node_id': nid, 'role': role, 'seed': False})
        row = {
            'judson_concept_id': cid,
            'label': label,
            'confidence': conf,
            'justification': justification,
            'mathlib_realizations': reals,
            'typeclass_general': label == 'more_general',
            'lean_verified': 'not_applicable',
        }
        # Brief 6 A3: audited full/partial lean vocabulary, consistent with the
        # judson/ernst sources. not_formalised rows record why.
        if cid in CHECK_STATUS:
            row['lean_verified'] = CHECK_STATUS[cid]
            if cid in HYPOTHESIS_AUDIT:
                audit = HYPOTHESIS_AUDIT[cid]
                row['lean_hypothesis_audit'] = audit
                if audit.get('flags') and CHECK_STATUS[cid] == 'verified_full'                         and not audit.get('note', '').startswith('RESOLVED'):
                    violations.append(f'{cid}: hypothesis audit has unresolved flags but status verified_full')
        elif cid in NOT_FORMALISED:
            row['lean_verified'] = 'not_formalised'
            row['lean_not_formalised_reason'] = NOT_FORMALISED[cid]
        if mismatches:
            row['convention_mismatch'] = mismatches
        rows.append(row)

    # blanket none rows for examples and any uncovered concept
    covered = set(tables)
    for cid in sorted(new_ids - covered):
        c = concepts[cid]
        is_example = any('example' in (rz.get('node_id') or '') for rz in c.get('realizations', []))
        if is_example:
            rows.append({
                'judson_concept_id': cid,
                'label': 'none',
                'confidence': 0.6,
                'justification': 'worked example instantiating definitions; mathlib has no worked-example registry to align it to',
                'mathlib_realizations': [],
                'typeclass_general': False,
                'lean_verified': 'not_applicable',
            })
        else:
            violations.append(f'{cid}: non-example concept has no authored alignment row')

    # enforcement
    for row in rows:
        cid = row['judson_concept_id']
        kind = concepts.get(cid, {}).get('kind', '?')
        if row['label'] != 'none' and kind == 'result':
            entry = cov.get(cid)
            if entry is None:
                violations.append(f'{cid}: result-kind aligned row missing coverage entry')
            else:
                claims = entry['claims']
                nulls = sum(1 for cl in claims if cl['realization'] is None)
                if nulls == len(claims):
                    violations.append(f'{cid}: all claims unrealized but label {row["label"]} (should be none)')
                elif nulls > 0 and row['label'] in FULL_LABELS:
                    violations.append(f'{cid}: {nulls}/{len(claims)} claims unrealized but label {row["label"]} (cap: partial)')
                row['coverage'] = entry

        just = row.get('justification') or ''
        for pat in PLACEHOLDER_PATTERNS:
            if pat.search(just):
                violations.append(f'{cid}: placeholder text in justification ({pat.pattern!r}): {just[:110]}')
                break

    outdir = os.path.join(ROOT, 'data/alignment/fields_v1')
    os.makedirs(outdir, exist_ok=True)
    if violations:
        print(f'VIOLATIONS ({len(violations)}):')
        for v in violations[:60]:
            print(' ', v)
        sys.exit(1)

    rows.sort(key=lambda r: r['judson_concept_id'])
    with open(os.path.join(outdir, 'alignment.jsonl'), 'w', encoding='utf-8', newline='\n') as f:
        for r in rows:
            f.write(json.dumps(r, ensure_ascii=False) + '\n')
    dist = {}
    for r in rows:
        dist[r['label']] = dist.get(r['label'], 0) + 1
    report = {'total_rows': len(rows), 'label_distribution': dist,
              'by_discipline': {}}
    for r in rows:
        d = concepts[r['judson_concept_id']].get('discipline')
        report['by_discipline'].setdefault(d, {})
        report['by_discipline'][d][r['label']] = report['by_discipline'][d].get(r['label'], 0) + 1
    with open(os.path.join(outdir, 'report.json'), 'w', encoding='utf-8', newline='\n') as f:
        json.dump(report, f, indent=2)
    print('wrote fields alignment v1:', len(rows), 'rows')
    print('labels:', dist)
    print('by discipline:', json.dumps(report['by_discipline'], sort_keys=True))


if __name__ == '__main__':
    main()
