"""Absence-claim protocol (Brief 10 A3).

Any claim that something is absent/missing/a gap/blocked in mathlib needs a
search record in data/absence_claims.jsonl. This module provides the search
machinery: name search over the pinned tree, extraction-nodes check, and
optionally the same against a current-master checkout.
"""
import json
import re
import sys
from pathlib import Path

MATHLIB = Path('lean/.lake/packages/mathlib/Mathlib')
ORDER_NODES = Path('data/mathlib_order/nodes.jsonl')
CLAIMS = Path('data/absence_claims.jsonl')


def _iter_mathlib_files(root=MATHLIB):
    for p in root.rglob('*.lean'):
        yield p


def name_search(patterns):
    """Search each pattern over the whole pinned Mathlib tree (python-native,
    no external grep dependency). Records per pattern: files containing the
    string, definition-level hits, first hits."""
    results = {}
    for pat in patterns:
        rx = re.compile(re.escape(pat))
        rx_def = re.compile(r'(?:theorem|lemma|def|instance)\s+' + re.escape(pat))
        files_with, defs = 0, []
        for p in _iter_mathlib_files():
            try:
                txt = p.read_text(encoding='utf-8', errors='replace')
            except OSError:
                continue
            if rx.search(txt):
                files_with += 1
            for i, line in enumerate(txt.split('\n'), 1):
                if rx_def.search(line):
                    defs.append(f'{p.relative_to(MATHLIB)}:{i}: {line.strip()[:110]}')
                    if len(defs) >= 4:
                        break
        results[pat] = {
            'files_with_string': files_with,
            'definition_hits': len(defs),
            'first_definitions': defs[:4],
        }
    return results


def extraction_nodes_check(terms, nodes_path=ORDER_NODES):
    """Check the project's own extraction for matching declaration names."""
    if not nodes_path.exists():
        return {'error': 'nodes file missing'}
    names = []
    with open(nodes_path, encoding='utf-8') as f:
        for line in f:
            try:
                names.append(json.loads(line).get('name', ''))
            except json.JSONDecodeError:
                pass
    out = {}
    for t in terms:
        hits = [n for n in names if t.lower() in n.lower()]
        out[t] = {'count': len(hits), 'first': hits[:5]}
    return out


def write_claim(claim_id, text, context, name_patterns, node_terms,
                name_results=None, node_results=None, verdict='open', notes=''):
    rec = {
        'claim_id': claim_id,
        'claim': text,
        'context': context,
        'name_search_patterns': name_patterns,
        'name_search': name_results if name_results is not None else name_search(name_patterns),
        'extraction_nodes_terms': node_terms,
        'extraction_nodes': node_results if node_results is not None else extraction_nodes_check(node_terms),
        'verdict': verdict,
        'notes': notes,
    }
    existing = []
    if CLAIMS.exists():
        with open(CLAIMS, encoding='utf-8') as f:
            existing = [json.loads(l) for l in f if l.strip()]
    existing = [r for r in existing if r['claim_id'] != claim_id]
    existing.append(rec)
    with open(CLAIMS, 'w', encoding='utf-8', newline='\n') as f:
        for r in existing:
            f.write(json.dumps(r, ensure_ascii=False) + '\n')
    return rec


if __name__ == '__main__':
    sys.stdout.reconfigure(encoding='utf-8', errors='replace')
    r = name_search(['toSetOfIsAtom'])
    print(json.dumps(r, indent=1)[:500])
