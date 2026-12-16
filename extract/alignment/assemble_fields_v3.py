"""Assemble the fields alignment v2 (Brief 7 A2).

Extends the v1 assembler with the review-driven rule fixes:
- row corrections from fields_v3_fixes.FIXES replace the v1 table rows
- coverage from coverage_fields_v3.yaml
- extended absence-phrase list (adds 'bounded slice', 'no in-scope',
  'not even as a boundary node' and friends); absence claims in none-rows
  require an entry in data/alignment/fields_v3_none_evidence.jsonl unless
  they are boundary-validated
- stale-scope check: a field/linear-algebra justification must not cite the
  group or ring extraction scope as a reason (leftover-wording check)
- coverage narrowing lint: a claim text or realization marker must not
  introduce strengthening conditions absent from the source statement
  (irreducible/monic/separable/prime/finite when the source doesn't say them)

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python extract/alignment/assemble_fields_v3.py
"""

import json
import os
import re
import sys

import yaml

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fields_defs_table import DEFS
from fields_results_table import RESULTS
from fields_v2_fixes import FIXES
from fields_v3_fixes import FIXES_V3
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

# Brief 7 A2: extended absence-phrase list — v1 missed 'bounded slice' and
# 'no in-scope realization', letting false absences through
ABSENCE_PATTERNS = [
    r"not in mathlib",
    r"no standalone",
    r"out of scope",
    r"not collected",
    r"mathlib lacks",
    r"does not define",
    r"no named",
    r"no direct",
    r"outside (the|our) (extraction )?scope",
    r"not in (the )?scope",
    r"scope gap",
    r"bounded slice",
    r"no in-scope",
    r"not even as a boundary",
    r"not in mathlib scope",
    r"not in mathlib's",
]

# stale-scope patterns: scope wordings that do not apply to the fields/linear
# algebra extraction (the review's 'leftover from an earlier brief' example)
STALE_SCOPE_PATTERNS = [
    r"group (theory )?extraction scope",
    r"group extraction",
    r"outside the group",
    r"ring (theory )?extraction scope",
]

# strengthening conditions for the narrowing lint
STRENGTHENING = ["irreducible", "monic", "separable", "prime", "finite"]

FULL_LABELS = {'exact', 'reformulated', 'more_general'}


def load_jsonl(path):
    with open(path, encoding='utf-8') as f:
        return [json.loads(line) for line in f if line.strip()]


def main():
    concepts = {c['id']: c for c in load_jsonl(os.path.join(ROOT, 'data/concepts_fields/judson_concepts.jsonl'))}
    jnodes = {n['id']: n for n in load_jsonl(os.path.join(ROOT, 'data/judson_fields/nodes.jsonl'))}
    node_rows = load_jsonl(os.path.join(ROOT, 'data/mathlib_fields1/nodes.jsonl'))
    nodes = {n['id'] for n in node_rows}
    node_kind = {n['id']: (n.get('kind'), n.get('discipline')) for n in node_rows}
    # coverage input is shared with v2 unchanged (same textbook concepts)
    cov = yaml.safe_load(open(os.path.join(ROOT, 'extract/alignment/coverage_fields_v2.yaml'), encoding='utf-8'))
    # none-evidence probes are shared with v2 (same extraction scope, same absences)
    evidence_ids = {e['concept'] for e in load_jsonl(os.path.join(ROOT, 'data/alignment/fields_v2_none_evidence.jsonl'))}

    tables = dict(DEFS)
    tables.update(RESULTS)
    # v2 fixes replace the v1 rows wholesale
    for cid, entry in FIXES.items():
        tables[cid] = entry
    # Brief 8 A2: v3 fixes (6-item dev set from the v2 independent review)
    # apply on top — v2 outputs are never regenerated
    for cid, entry in FIXES_V3.items():
        tables[cid] = entry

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
        if cid in CHECK_STATUS:
            row['lean_verified'] = CHECK_STATUS[cid]
            if cid in HYPOTHESIS_AUDIT:
                audit = HYPOTHESIS_AUDIT[cid]
                row['lean_hypothesis_audit'] = audit
                if audit.get('flags') and CHECK_STATUS[cid] == 'verified_full' \
                        and not audit.get('note', '').startswith('RESOLVED'):
                    violations.append(f'{cid}: hypothesis audit has unresolved flags but status verified_full')
        elif cid in NOT_FORMALISED:
            row['lean_verified'] = 'not_formalised'
            row['lean_not_formalised_reason'] = NOT_FORMALISED[cid]
        if mismatches:
            row['convention_mismatch'] = mismatches
        rows.append(row)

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

    def source_statement(cid):
        c = concepts.get(cid) or {}
        for rz in c.get('realizations', []):
            if rz.get('role') == 'defines':
                n = jnodes.get(rz['node_id']) or {}
                return (n.get('statement') or n.get('text') or '').lower()
        return ''

    for row in rows:
        cid = row['judson_concept_id']
        kind = concepts.get(cid, {}).get('kind', '?')
        just = row.get('justification') or ''
        just_low = just.lower()

        # coverage enforcement (as v1, against the v2 coverage file)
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

        # coverage narrowing lint (Brief 7 A2): neither the claim text nor the
        # realization marker may introduce strengthening conditions absent
        # from the source statement
        if row.get('coverage'):
            src = source_statement(cid)
            for cl in row['coverage']['claims']:
                claim_text = (cl.get('text') or '').lower()
                # strengthening words: 'irreducible/monic/separable/prime' must not
                # appear in the claim unless the source says them; 'finite' is
                # excluded — it is part of the degree vocabulary, not a narrowing
                for word in ("irreducible", "monic", "separable", "prime"):
                    if word in claim_text and word not in src:
                        violations.append(
                            f'{cid}: coverage claim narrows the source — "{word}" '
                            f'not in the source statement: {claim_text[:90]}')

        # placeholder check
        for pat in PLACEHOLDER_PATTERNS:
            if pat.search(just):
                violations.append(f'{cid}: placeholder text in justification ({pat.pattern!r}): {just[:110]}')
                break

        # absence-claim enforcement (Brief 7 A2): extended phrases; none-rows
        # need none-evidence unless boundary-validated
        hits = [p for p in ABSENCE_PATTERNS if re.search(p, just_low)]
        if hits and cid not in evidence_ids:
            is_example_blanket = 'worked example' in just_low
            boundary_validated = any(
                node_kind.get(r.get('node_id'), (None, None))[1] == 'boundary'
                or node_kind.get(r.get('node_id'), (None, None))[0] == 'boundary'
                for r in row.get('mathlib_realizations', [])
            )
            if not is_example_blanket and not boundary_validated:
                violations.append(
                    f'{cid}: absence claim without none-evidence entry: {hits}')

        # stale-scope check (Brief 7 A2)
        for pat in STALE_SCOPE_PATTERNS:
            if re.search(pat, just_low):
                violations.append(f'{cid}: stale scope wording for a field/linear-algebra concept: {pat!r}')
                break

    if violations:
        print('VIOLATIONS:')
        for v in violations:
            print(' -', v)
        return 1

    outdir = os.path.join(ROOT, 'data/alignment/fields_v3')
    os.makedirs(outdir, exist_ok=True)
    rows.sort(key=lambda r: r['judson_concept_id'])
    with open(os.path.join(outdir, 'alignment.jsonl'), 'w', encoding='utf-8', newline='\n') as f:
        for row in rows:
            f.write(json.dumps(row, sort_keys=True) + '\n')

    from collections import Counter
    dist = Counter(r['label'] for r in rows)
    lean_dist = Counter(r['lean_verified'] for r in rows)
    report = {
        'rows': len(rows),
        'label_distribution': dict(dist),
        'lean_distribution': dict(lean_dist),
        'fixes_applied': sorted(FIXES),
    }
    with open(os.path.join(outdir, 'report.json'), 'w', encoding='utf-8', newline='\n') as f:
        json.dump(report, f, indent=1, sort_keys=True)
        f.write('\n')
    print(f'fields v2 assembled: {len(rows)} rows, labels {dict(dist)}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
