"""Brief 10 B3: candidate generation v2.

Applies the frozen v2 operators to the v2 source inventory. Statement-rewriting
operators use pattern-targeted rewrites (only shapes that rewrite cleanly are
generated; everything else is the gates' job). Output: raw candidates pre-gate.
"""
import json
import re
import sys
from pathlib import Path

sys.stdout.reconfigure(encoding='utf-8', errors='replace')

CACHE = json.load(open('data/generalise/stmt_cache.json', encoding='utf-8'))
INV = json.load(open('data/generalise_v2/source_inventory.json', encoding='utf-8'))['inventory']

TC_TRANSFORMS = {
    'tc-field-to-divisionring': [('Field', 'DivisionRing')],
    'tc-field-to-commring-domain': [('Field', 'CommRing')],
    'tc-divisionring-to-ring': [('DivisionRing', 'Ring')],
    'tc-commring-to-ring': [('CommRing', 'Ring')],
    'tc-isdomain-to-nozerodivisors': [('IsDomain', 'NoZeroDivisors')],
    'tc-commgroup-to-group': [('CommGroup', 'Group')],
    'tc-group-to-divisionmonoid': [('Group', 'DivisionMonoid')],
    'tc-group-to-monoid': [('Group', 'Monoid')],
}

# map evidence: brief-9 kind assignments where the source overlaps, plus
# dictionary-pair structure membership
V1_KIND = {}
try:
    for line in open('data/generalise/candidates_shaped.jsonl', encoding='utf-8'):
        r = json.loads(line)
        src = r['id'].split('|')[0]
        if r.get('kind') == 'map_guided':
            V1_KIND[src] = 'map_guided'
except FileNotFoundError:
    pass

# alignment realizations across every discipline count as map evidence
import os as _os
ALIGN_REALS = set()
for _root, _dirs, _fs in _os.walk('data/alignment'):
    for _f in _fs:
        if _f.endswith('.jsonl') and 'regression' not in _f and 'candidates' not in _f:
            try:
                for _line in open(_os.path.join(_root, _f), encoding='utf-8'):
                    try:
                        _r = json.loads(_line)
                    except json.JSONDecodeError:
                        continue
                    for _m in _r.get('mathlib_realizations', []) or []:
                        if isinstance(_m, dict) and _m.get('node_id'):
                            ALIGN_REALS.add(_m['node_id'])
                        elif isinstance(_m, str):
                            ALIGN_REALS.add(_m)
            except FileNotFoundError:
                pass


def transform_typeclass(stmt, op_id):
    """Apply textual typeclass substitution. Returns weakened statement or None."""
    pairs = TC_TRANSFORMS[op_id]
    out = stmt
    changed = False
    for old, new in pairs:
        # match binder occurrences: `[Field X]` or `[inst : Field X]` forms
        pat = re.compile(r'(\[[^\]:]*?:\s*)?' + re.escape(old) + r'\s')
        if pat.search(out):
            out = re.sub(r'(\[[^\]:]*?:\s*)?' + re.escape(old) + r'(\s)', lambda m: (m.group(1) or '') + new + m.group(2), out, count=1)
            changed = True
    if not changed:
        return None
    return out


def transform_finite_drop(stmt, guarded):
    """Remove one Fintype/Finite binder. Guarded variant tags card mentions."""
    card_risk = bool(re.search(r'Nat\.card|Fintype\.card', stmt))
    if guarded and not card_risk:
        return None, None
    if not guarded and card_risk:
        return None, None  # plain drop not used when card present
    m = re.search(r'\[[^\]]*?:\s*(Fintype|Finite)\s[^\]]*\]\s*', stmt)
    if not m:
        m = re.search(r'\[(Fintype|Finite)\s[^\]]*\]\s*', stmt)
    if not m:
        return None, None
    out = stmt[:m.start()] + stmt[m.end():]
    out = re.sub(r'\s+', ' ', out).strip()
    return out, ('card_degenerate_risk' if card_risk else None)


def transform_roots_rewrite(stmt):
    """rw-roots-to-evalset: rewrite roots multiset cardinality statements to
    eval-set form. Only the clean shapes generate."""
    if '.roots' not in stmt:
        return None
    # shape: ... p.roots.card <= ... or Multiset.card p.roots — rewrite to root set ncard
    if 'roots.card' in stmt or 'card p.roots' in stmt or 'p.roots.card' in stmt:
        out = stmt.replace('p.roots.card', '(Set.ncard {x | Polynomial.eval x p = 0})')
        out = out.replace('(p.roots).card', '(Set.ncard {x | Polynomial.eval x p = 0})')
        # the weakening is in the typeclass binders too: Field/CommRing+IsDomain to DivisionRing
        if 'Field' in out:
            out = re.sub(r'(\[[^\]:]*?:\s*)?Field(\s)', lambda m: (m.group(1) or '') + 'DivisionRing' + m.group(2), out, count=1)
        elif 'CommRing' in out:
            out = re.sub(r'(\[[^\]:]*?:\s*)?CommRing(\s)', lambda m: (m.group(1) or '') + 'Ring' + m.group(2), out, count=1)
        else:
            return None
        # drop now-invalid IsDomain binder if present
        out = re.sub(r'\s*\[[^\]]*?:\s*IsDomain\s[^\]]*\]', '', out, count=1)
        out = re.sub(r' +', ' ', out)
        return out
    return None


def transform_ideal_twosided(stmt):
    """rw-ideal-twosided: CommRing -> Ring, keep Ideal, requiring the statement
    mention Ideal. Two-sidedness is added as a hypothesis binder where quotients appear."""
    if 'Ideal' not in stmt or 'CommRing' not in stmt:
        return None
    out = re.sub(r'(\[[^\]:]*?:\s*)?CommRing(\s)', lambda m: (m.group(1) or '') + 'Ring' + m.group(2), stmt, count=1)
    if '⧸' in out or 'Quotient' in out:
        # add the IsTwoSided instance binder after the ideal binder — textual insertion
        m = re.search(r'(\{I\s*:\s*Ideal\s[^}]*\}|\(I\s*:\s*Ideal\s[^)]*\))', out)
        if m:
            out = out[:m.end()] + ' [I.IsTwoSided]' + out[m.end():]
        else:
            return None
    return out


def transform_ideal_left(stmt):
    """rw-ideal-left: same but no two-sidedness and no quotient statements."""
    if 'Ideal' not in stmt or 'CommRing' not in stmt:
        return None
    if '⧸' in stmt or 'Quotient' in stmt:
        return None
    out = re.sub(r'(\[[^\]:]*?:\s*)?CommRing(\s)', lambda m: (m.group(1) or '') + 'Ring' + m.group(2), stmt, count=1)
    return out


def generate():
    cands = []
    seen_stmt = set()
    for group, names in INV.items():
        for name in names:
            rec = CACHE.get(name)
            if not rec:
                continue
            stmt = rec.get('statement', '').strip()
            if not stmt or '∃' in stmt and ': ∃' not in stmt[:20]:
                pass  # existentials inside are fine; gate decides elaboration
            if len(stmt) > 600:
                continue
            for op_id in TC_TRANSFORMS:
                wk = transform_typeclass(stmt, op_id)
                if wk and wk != stmt and wk not in seen_stmt:
                    seen_stmt.add(wk)
                    cands.append({'source': name, 'operator': op_id, 'weakened_stmt': wk,
                                  'orig_stmt': stmt, 'module': rec.get('module', ''),
                                  'group': group})
            for guarded, op_id in ((False, 'tc-finite-drop'), (True, 'tc-finite-drop-guarded')):
                wk, tag = transform_finite_drop(stmt, guarded)
                if wk and wk != stmt and wk not in seen_stmt:
                    seen_stmt.add(wk)
                    c = {'source': name, 'operator': op_id, 'weakened_stmt': wk,
                         'orig_stmt': stmt, 'module': rec.get('module', ''), 'group': group}
                    if tag:
                        c['tags'] = [tag]
                    cands.append(c)
            wk = transform_roots_rewrite(stmt)
            if wk and wk not in seen_stmt:
                seen_stmt.add(wk)
                cands.append({'source': name, 'operator': 'rw-roots-to-evalset', 'weakened_stmt': wk,
                              'orig_stmt': stmt, 'module': rec.get('module', ''), 'group': group})
            for op_id, fn in (('rw-ideal-twosided', transform_ideal_twosided), ('rw-ideal-left', transform_ideal_left)):
                wk = fn(stmt)
                if wk and wk != stmt and wk not in seen_stmt:
                    seen_stmt.add(wk)
                    cands.append({'source': name, 'operator': op_id, 'weakened_stmt': wk,
                                  'orig_stmt': stmt, 'module': rec.get('module', ''), 'group': group})
    # evidence assignment: map evidence if the source was map-guided in v1
    for c in cands:
        c['evidence'] = 'map' if (c['source'] in V1_KIND or c['source'] in ALIGN_REALS) else 'none'
    return cands


if __name__ == '__main__':
    cands = generate()
    print(f'raw candidates: {len(cands)}')
    from collections import Counter
    print('by operator:', dict(Counter(c['operator'] for c in cands)))
    print('with map evidence:', sum(1 for c in cands if c['evidence'] == 'map'))
    print('roots-rewrite candidates:', sum(1 for c in cands if c['operator'] == 'rw-roots-to-evalset'))
    with open('data/generalise_v2/raw_candidates.jsonl', 'w', encoding='utf-8', newline='\n') as f:
        for c in cands:
            f.write(json.dumps(c, ensure_ascii=False) + '\n')
    print('written data/generalise_v2/raw_candidates.jsonl')
