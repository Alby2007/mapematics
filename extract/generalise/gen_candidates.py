"""B2 candidate generation: apply frozen operators to aligned-concept
realizations and their mathlib neighbours.

Input: data/generalise/operators.jsonl (FROZEN), source inventory, stmt cache.
Output: raw candidate list (pre-gate) — compile gates run separately.
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.stdout.reconfigure(encoding='utf-8', errors='replace')

# operator binder transformations: pattern in statement -> replacement
# keyed by operator id from the frozen file
TC_TRANSFORMS = {
    'tc-field-to-divisionring': [('Field', 'DivisionRing')],
    'tc-field-to-commring-domain': [('Field', 'CommRing')],  # adds IsDomain separately
    'tc-divisionring-to-ring': [('DivisionRing', 'Ring')],
    'tc-commring-to-ring': [('CommRing', 'Ring')],
    'tc-isdomain-to-nozerodivisors': [('IsDomain', 'NoZeroDivisors')],
    'tc-commgroup-to-group': [('CommGroup', 'Group')],
    'tc-group-to-divisionmonoid': [('Group', 'DivisionMonoid')],
    'tc-group-to-monoid': [('Group', 'Monoid')],
}
DROP_TRANSFORMS = {
    'tc-fintype-drop': 'Fintype',
    'tc-finite-drop': 'Finite',
    'tc-modulefinite-drop': 'Module.Finite',
}


def normalize_universes(stmt):
    """Type u / Type u_1 -> Type*, so statements elaborate standalone."""
    return re.sub(r'Type\s+u[_\d]*', 'Type*', stmt)


def instance_binders(stmt):
    """Extract [name : Class X] binder segments."""
    return re.findall(r'\[[^\[\]]*?:\s*[^\[\]]+\]', stmt)


def apply_tc_weakening(stmt, cls_from, cls_to):
    """Replace exactly one instance binder of class cls_from with cls_to."""
    # match binder like [inst : Field R] or [Field R]
    pat = re.compile(r'\[([^\[\]:]*?:\s*)?' + re.escape(cls_from) + r'(\s+[A-Za-z]\w*)\]')
    m = pat.search(stmt)
    if not m:
        return None
    binder = m.group(0)
    inner = binder[1:-1]
    if ':' in inner:
        name, rest = inner.split(':', 1)
        new_binder = '[' + name + ':' + rest.replace(cls_from, cls_to, 1) + ']'
    else:
        new_binder = '[' + inner.replace(cls_from, cls_to, 1) + ']'
    return stmt[:m.start()] + new_binder + stmt[m.end():]


def apply_drop(stmt, cls):
    """Remove one instance binder of the given class."""
    pat = re.compile(r'\s*\[([^\[\]:]*?:\s*)?' + re.escape(cls) + r'(\s+[A-Za-z][\w.]*)*\]')
    m = pat.search(stmt)
    if not m:
        return None
    return stmt[:m.start()] + stmt[m.end():]


def main():
    inv = json.load(open(ROOT / 'data/generalise/source_inventory.json'))
    stmts = json.load(open(ROOT / 'data/generalise/stmt_cache.json'))
    dictionary = [json.loads(l) for l in open(ROOT / 'data/predictions_v2/dictionary.jsonl', encoding='utf-8')]

    # declarations in dictionary realization sets (map-guided selection)
    map_decls = {}
    for pair in dictionary:
        for side in ('realizations_a', 'realizations_b'):
            for rd in pair.get(side, []):
                map_decls.setdefault(rd, []).append(pair['pair_id'] + ':tier' + str(pair['tier']))

    # neighbour rule (frozen): declarations sharing a module with a dictionary
    # realization carry the pair as motivating evidence
    map_mods = {}
    for d in map_decls:
        if d in stmts and stmts[d].get('module', '?') != '?':
            map_mods.setdefault(stmts[d]['module'], []).extend(map_decls[d])

    def evidence_for(d, module):
        if d in map_decls:
            return ';'.join(map_decls[d]), True
        if module in map_mods:
            ev = sorted(set(map_mods[module]))
            return ';'.join(ev[:2]) + ':neighbour', True
        return 'blind', False

    # source pool: aligned-concept realizations PLUS neighbours in map modules
    # (frozen rule: sources include direct mathlib neighbours)
    pool = {}
    for disc, decls in inv.items():
        for d in decls:
            pool[d] = disc
    for mod in map_mods:
        for name, info in stmts.items():
            if info.get('module') == mod and name not in pool:
                pool[name] = 'neighbour:' + mod
    print(f'source pool: {len(pool)} declarations')

    out = []
    seen = set()
    n_map, n_blind = 0, 0
    for d, disc in pool.items():
        if True:
            pass
    for disc, decls in [('_pool', list(pool))]:
        for d in decls:
            if d not in stmts:
                continue
            info = stmts[d]
            raw = normalize_universes(info['statement'])
            disc = pool.get(d, '?')
            # typeclass weakening operators
            for op_id, transforms in TC_TRANSFORMS.items():
                cls_from, cls_to = transforms[0]
                if not re.search(r'\[[^\]]*' + re.escape(cls_from) + r'\s', raw):
                    continue
                new = apply_tc_weakening(raw, cls_from, cls_to)
                if not new or new == raw:
                    continue
                if op_id == 'tc-field-to-commring-domain':
                    # needs IsDomain added — skip complex multi-binder edits
                    continue
                cid = f'{d}|{op_id}'
                if cid in seen:
                    continue
                seen.add(cid)
                ev_text, guided = evidence_for(d, stmts[d].get('module', '?'))
                evidence = ev_text
                out.append({
                    'id': cid, 'source_decl': d, 'operator': op_id,
                    'kind': 'map_guided' if guided else 'blind',
                    'map_evidence': evidence,
                    'original_stmt': raw, 'weakened_stmt': new,
                    'discipline': disc, 'module': info.get('module', '?'),
                })
                if guided:
                    n_map += 1
                else:
                    n_blind += 1
            # hypothesis/instance dropping operators
            for op_id, cls in DROP_TRANSFORMS.items():
                if not re.search(r'\[[^\]]*' + re.escape(cls) + r'[\s\]]', raw):
                    continue
                new = apply_drop(raw, cls)
                if not new or new == raw:
                    continue
                cid = f'{d}|{op_id}'
                if cid in seen:
                    continue
                seen.add(cid)
                ev_text, guided = evidence_for(d, stmts[d].get('module', '?'))
                evidence = ev_text
                out.append({
                    'id': cid, 'source_decl': d, 'operator': op_id,
                    'kind': 'map_guided' if guided else 'blind',
                    'map_evidence': evidence,
                    'original_stmt': raw, 'weakened_stmt': new,
                    'discipline': disc, 'module': info.get('module', '?'),
                })
                if guided:
                    n_map += 1
                else:
                    n_blind += 1

    with open(ROOT / 'data/generalise/raw_candidates.jsonl', 'w', encoding='utf-8', newline='\n') as f:
        for c in out:
            f.write(json.dumps(c, ensure_ascii=False) + '\n')
    print(f'raw candidates: {len(out)} (map-guided {n_map}, blind {n_blind})')
    from collections import Counter
    print('by operator:', dict(Counter(c['operator'] for c in out).most_common()))


if __name__ == '__main__':
    main()
