"""Brief 9 atlas update: add order_theory as a fifth cluster, generalisation
results, and boundary links. Appends to the existing atlas.json without
re-running the four-discipline export.
"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def load_jsonl(path):
    p = ROOT / path
    if not p.exists():
        return []
    return [json.loads(l) for l in open(p, encoding='utf-8') if l.strip()]


def main():
    atlas_fp = ROOT / 'viewer/data/atlas.json'
    atlas = json.load(open(atlas_fp, encoding='utf-8'))

    concepts = load_jsonl('data/judson_order/concepts.jsonl')
    alignment = {r['judson_concept_id']: r for r in load_jsonl('data/alignment/order/alignment.jsonl')}
    edges = load_jsonl('data/judson_order/edges.v2.jsonl')
    outcomes = load_jsonl('data/generalise/final_outcomes.jsonl')

    existing_ids = {n['id'] for n in atlas['nodes']}
    added_nodes = 0
    for c in concepts:
        if c['id'] in existing_ids:
            continue
        a = alignment.get(c['id'], {})
        atlas['nodes'].append({
            'id': c['id'],
            'name': c.get('name', c['id']),
            'kind': 'concept',
            'discipline': 'order_theory',
            'disciplines_all': None,
            'statement': str(c.get('statement', ''))[:400],
            'alignment_label': a.get('label', 'none'),
            'mathlib_realizations': [r['node_id'] for r in a.get('mathlib_realizations', [])][:3],
        })
        existing_ids.add(c['id'])
        added_nodes += 1

    # order-internal dependency links
    added_links = 0
    aligned_ids = {cid for cid, a in alignment.items() if a.get('mathlib_realizations')}
    for e in edges:
        if e['src'] in aligned_ids and e['dst'] in aligned_ids:
            atlas['links'].append({
                'src': e['src'], 'dst': e['dst'],
                'type': 'dependency',
                'disciplines': ['order_theory', 'order_theory'],
                'evidence': {'kind': 'dependency', 'relations': [e.get('relation', '?')],
                             'provenance': e.get('provenance', '?')},
            })
            added_links += 1

    # generalisation result nodes: the resolved outcomes of Part B
    gen_added = 0
    for o in outcomes:
        if o['outcome'] in ('already_general', 'refuted', 'generalisation_proved'):
            nid = f"gen-{o['id'][:60]}"
            atlas['nodes'].append({
                'id': nid,
                'name': f"{o['source_decl']} weakened ({o['operator']})",
                'kind': 'generalisation',
                'discipline': 'cross-cutting',
                'statement': o['note'][:300],
                'outcome': o['outcome'],
                'map_guided': o['kind'] == 'map_guided',
            })
            gen_added += 1

    # boundary links: the machine-verified breaks
    boundaries = [
        {'id': 'boundary-fermat-zmod4', 'name': 'x^q = x fails in ZMod 4 (2^4 = 0 != 2)',
         'note': 'finitefield-finitering pair; smallest counterexample order 4; machine-decided'},
        {'id': 'boundary-units-zmod8', 'name': 'units of ZMod 8 not cyclic (Klein four)',
         'note': 'finitefield-finitering / units-ringunit pairs; machine-verified in Brief 8, reconfirmed'},
        {'id': 'boundary-quotient-is2sided', 'name': 'Ring (R ⧸ I) needs IsTwoSided',
         'note': 'naive typeclass weakening invalid; refined version already in mathlib'},
    ]
    for bd in boundaries:
        atlas['nodes'].append({
            'id': bd['id'], 'name': bd['name'], 'kind': 'boundary',
            'discipline': 'cross-cutting', 'statement': bd['note'],
        })

    if 'order_theory' not in atlas.get('disciplines', []):
        atlas.setdefault('disciplines', []).append('order_theory')
    atlas.setdefault('stats', {})['brief9'] = {
        'order_nodes_added': added_nodes,
        'order_dependency_links': added_links,
        'generalisation_nodes': gen_added,
        'boundary_nodes': len(boundaries),
    }
    json.dump(atlas, open(atlas_fp, 'w', encoding='utf-8'), ensure_ascii=False, indent=1)
    print(f'atlas updated: +{added_nodes} order nodes, +{added_links} dependency links, '
          f'+{gen_added} generalisation nodes, +{len(boundaries)} boundary nodes')


if __name__ == '__main__':
    sys.exit(main())
