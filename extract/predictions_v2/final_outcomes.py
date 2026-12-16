"""Master consolidation: final outcome for every frozen candidate (D1 + D2-D4)."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent

def main():
    d1 = json.load(open(ROOT / 'data/predictions_v2/d1_results.json'))
    d2 = json.load(open(ROOT / 'data/predictions_v2/d2_outcomes.json'))
    cands = {}
    for line in open(ROOT / 'data/predictions_v2/candidates_v2.jsonl', encoding='utf-8'):
        r = json.loads(line)
        cands[r['id']] = r
    top = set(json.loads(l)['id'] for l in open(ROOT / 'data/predictions_v2/top_v2.jsonl', encoding='utf-8'))
    base = set(json.loads(l)['id'] for l in open(ROOT / 'data/predictions_v2/baseline_v2.jsonl', encoding='utf-8'))

    rows = []
    for rid in sorted(cands):
        c = cands[rid]
        rec = {'id': rid, 'generator': c['generator'], 'pair_id': c.get('pair_id'),
               'tier': c.get('tier'), 'rank': c.get('rank'),
               'list': 'top' if rid in top else ('baseline' if rid in base else 'neither')}
        r1 = d1.get(rid, {})
        rec['d1_outcome'] = r1.get('outcome')
        rec['d1_lemma'] = r1.get('lemma')
        if rid in d2:
            rec['final_outcome'] = d2[rid]['outcome']
            rec['method'] = d2[rid]['method']
            rec['note'] = d2[rid]['note']
            if 'proof_file' in d2[rid]:
                rec['proof_file'] = d2[rid]['proof_file']
        else:
            rec['final_outcome'] = r1.get('outcome', 'untested')
            rec['method'] = 'exact?'
        rows.append(rec)

    with open(ROOT / 'data/predictions_v2/final_outcomes.jsonl', 'w', encoding='utf-8') as f:
        for r in rows:
            f.write(json.dumps(r) + '\n')
    from collections import Counter
    print('final outcomes:', Counter(r['final_outcome'] for r in rows))
    print('rows:', len(rows))

if __name__ == '__main__':
    main()
