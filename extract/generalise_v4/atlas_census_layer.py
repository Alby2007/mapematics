"""Brief 12 C3/F: atlas census layer — each source lemma marked by how each weakening fared."""
import json
import os
import sys

sys.stdout.reconfigure(encoding='utf-8', errors='replace')
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))

GROUP_TO_DISCIPLINE = {
    'ring_theory': 'rings',
    'group_theory': 'groups',
    'polynomial': 'rings',
    'ideal_quotient': 'rings',
    'fields': 'fields',
    'linear_algebra': 'linear-algebra',
}


def main():
    atlas_path = os.path.join(ROOT, 'viewer/data/atlas.json')
    atlas = json.load(open(atlas_path, encoding='utf-8'))
    roll = json.load(open(os.path.join(ROOT, 'data/generalise_v4/census_rollup.json'), encoding='utf-8'))
    pool = [json.loads(l) for l in open(os.path.join(ROOT, 'data/generalise_v4/census_pool.jsonl'), encoding='utf-8')]

    existing_ids = {l.get('id') for l in atlas['links'] if 'id' in l}
    added = 0
    for p in pool:
        v = roll[p['gate_id']]
        if v['tier1_hit']:
            oc = 'already_general'
        elif v['tier2_hits']:
            oc = 'refuted_tier2'
        else:
            oc = 'unresolved'
        lid = f"census-{p['gate_id'][:40]}"
        if lid in existing_ids:
            continue
        wit = ''
        if v['tier2_hits']:
            wit = '; witness evidence: ' + ', '.join(sorted({h.split('-')[1] for h in v['tier2_hits']} if v['tier2_hits'] else set()))
        atlas['links'].append({
            'id': lid,
            'type': 'census_outcome',
            'outcome': oc,
            'operator': p['operator'],
            'brief': 12,
            'evidence': (f"census tier1+tier2 automated; evidence-class: {p['evidence']}"
                         + ('; cosmetic-risk flagged' if p.get('cosmetic_risk') else '') + wit)[:300],
            'src': p['source'],
            'dst': p['source'],
            'disciplines': [GROUP_TO_DISCIPLINE.get(p['group'], 'cross-cutting')],
            'position': -1,
        })
        added += 1
    json.dump(atlas, open(atlas_path, 'w', encoding='utf-8'), ensure_ascii=False, indent=1)
    print(f'atlas census layer: {added} links added (total {len(atlas["links"])})')


if __name__ == '__main__':
    main()
