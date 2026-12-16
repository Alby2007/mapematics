"""Brief 10 B2: source inventory v2.

Composition:
  1. the Brief 9 inventory names, filtered by the A4 compiler-generated exclusion rule;
  2. polynomial modules holding division, roots and degree results over fields;
  3. ideal-quotient, prime and maximal-ideal modules.

Only human-authored theorem/lemma declarations with proposition-shaped statements
are included. Reports the size before any generation, per the brief.
"""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from source_rules import is_compiler_generated

sys.stdout.reconfigure(encoding='utf-8', errors='replace')

CACHE = json.load(open('data/generalise/stmt_cache.json', encoding='utf-8'))
V1 = json.load(open('data/generalise/source_inventory.json', encoding='utf-8'))

POLY_MODULES = {
    'Algebra.Polynomial.FieldDivision',
    'Algebra.Polynomial.Division',
    'RingTheory.Polynomial.Eisenstein.Basic',
    'RingTheory.Polynomial.Vieta',
}
POLY_PREFIXES = ('Algebra.Polynomial.', 'RingTheory.Polynomial.')
IDEAL_PREFIXES = ('RingTheory.Ideal.Quotient', 'RingTheory.Ideal.Prime', 'RingTheory.Ideal.Maximal',
                  'RingTheory.Ideal.Basic', 'RingTheory.Ideal.Operations')
# keywords restricting to division/roots/degree content in polynomial modules
POLY_KEYWORDS = ('roots', 'degree', 'dvd', 'div', 'eval', 'IsUnit', 'irreducible', 'natDegree')
IDEAL_KEYWORDS = ('Quotient', 'IsPrime', 'IsMaximal', 'span', 'mul', 'add', 'mem')


def harvest():
    inv = {}
    # 1. brief-9 scope, exclusion-filtered
    excluded = []
    for disc, names in V1.items():
        kept = []
        for n in names:
            if is_compiler_generated(n):
                excluded.append(n)
                continue
            if n in CACHE and CACHE[n].get('kind') in ('theorem', 'lemma'):
                kept.append(n)
        inv[disc] = sorted(set(kept))
    # 2. polynomial modules
    poly = []
    for name, rec in CACHE.items():
        mod = rec.get('module', '')
        if not any(mod.startswith(p) for p in POLY_PREFIXES):
            continue
        if rec.get('kind') not in ('theorem', 'lemma'):
            continue
        if is_compiler_generated(name):
            excluded.append(name)
            continue
        if not any(k in name for k in POLY_KEYWORDS):
            continue
        stmt = rec.get('statement', '')
        if 'Field' not in stmt and 'IsDomain' not in stmt and 'CommRing' not in stmt:
            continue
        poly.append(name)
    inv['polynomial'] = sorted(set(poly))
    # 3. ideal modules
    ideal = []
    for name, rec in CACHE.items():
        mod = rec.get('module', '')
        if not any(mod.startswith(p) for p in IDEAL_PREFIXES):
            continue
        if rec.get('kind') not in ('theorem', 'lemma'):
            continue
        if is_compiler_generated(name):
            excluded.append(name)
            continue
        if not any(k in name for k in IDEAL_KEYWORDS):
            continue
        stmt = rec.get('statement', '')
        if 'CommRing' not in stmt and 'Ideal' not in stmt:
            continue
        ideal.append(name)
    inv['ideal_quotient'] = sorted(set(ideal))
    return inv, excluded


if __name__ == '__main__':
    inv, excluded = harvest()
    total = sum(len(v) for v in inv.values())
    print('inventory v2 composition:')
    for k, v in sorted(inv.items()):
        print(f'  {k}: {len(v)}')
    print(f'TOTAL: {total} (excluded {len(excluded)} compiler-generated/unavailable)')
    out = {'inventory': inv, 'excluded_count': len(excluded),
           'excluded_sample': sorted(excluded)[:20]}
    with open('data/generalise_v2/source_inventory.json', 'w', encoding='utf-8') as f:
        json.dump(out, f, ensure_ascii=False, indent=1)
    print('written to data/generalise_v2/source_inventory.json')
