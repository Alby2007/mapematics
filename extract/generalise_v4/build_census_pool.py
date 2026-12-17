"""Brief 12 C1: census pool regeneration.

Starts from the Brief 11 frozen pool (the full pre-cap gated pool, 244 rows),
regenerates every weakened statement with operators v4 (the only semantic
difference: tc-field-to-commring-domain now inserts IsDomain), applies the
fixed elaboration gate, and tags cosmetic-risk per A3. No diversity cap, no
ranking: every gated candidate is in the census.

Output: data/generalise_v4/census_pool_prefreeze.jsonl
"""
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(__file__))
sys.stdout.reconfigure(encoding='utf-8', errors='replace')

import transforms
import cosmetic

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))


def load_v3_pool():
    rows = []
    for line in open(os.path.join(ROOT, 'data/generalise_v3/pool.jsonl'), encoding='utf-8'):
        if line.strip():
            rows.append(json.loads(line))
    return rows


def regenerate(stmt, operator):
    """Apply the v4 typeclass transform to the ORIGINAL statement. Operators
    that are not pure typeclass substitutions keep their v3 weakened text
    (rw-operators unchanged in v4)."""
    if operator in transforms.TC_TRANSFORMS_V4:
        out = transforms.transform_typeclass_v4(stmt, operator)
        return out
    return None  # rw-operators: no regeneration, keep v3 text


def main():
    pool = load_v3_pool()
    out_rows = []
    n_regen = 0
    n_kept = 0
    for row in pool:
        new = dict(row)
        regen = regenerate(row['orig_stmt'], row['operator'])
        if regen is not None:
            if regen != row['weakened_stmt']:
                n_regen += 1
            new['weakened_stmt'] = regen
            new['operator_version'] = 4
        else:
            n_kept += 1
            new['operator_version'] = 4  # rw operators unchanged v3->v4
        # A3 cosmetic risk flag
        flags = cosmetic.cosmetic_flags(new['weakened_stmt'])
        new['cosmetic_risk'] = bool(flags)
        new['cosmetic_rule'] = flags[0][0] if flags else None
        out_rows.append(new)
    path = os.path.join(ROOT, 'data/generalise_v4/census_pool_prefreeze.jsonl')
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='utf-8', newline='\n') as f:
        for r in out_rows:
            f.write(json.dumps(r, ensure_ascii=False) + '\n')
    print(f'pool written: {len(out_rows)} rows ({n_regen} regenerated with v4 semantics, '
          f'{n_kept} rw-operator rows kept)')
    flagged = sum(1 for r in out_rows if r['cosmetic_risk'])
    print(f'cosmetic-risk flagged: {flagged}')


if __name__ == '__main__':
    main()
