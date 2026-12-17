"""D2 agent-tier freeze: two operator-matched arms of 15 each (guided / unguided),
seeded interleaved order, drawn from census `unresolved` candidates only.

Selection rule (frozen here, executed against the corrected census rollup):
- candidates: census outcome `unresolved` (no tier-1 hit, no tier-2 hit);
- exclude cosmetic_risk rows (they cannot produce meaningful results);
- operator-matched: for each operator, take min(n_guided, n_unguided) pairs,
  largest operators first, until 15 pairs are filled;
- seeded interleaving: rng seeded 12, order alternates arms with random tiebreak;
- writes data/generalise_v4/agent_tier_freeze.json + prints the table.
"""
import json
import os
import random
import sys
from collections import Counter, defaultdict

sys.stdout.reconfigure(encoding='utf-8', errors='replace')
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

roll = json.load(open(os.path.join(ROOT, 'data/generalise_v4/census_rollup.json')))
log = [json.loads(l) for l in open(os.path.join(ROOT, 'data/generalise_v4/census_log.jsonl'), encoding='utf-8')]
cosmetic = {r['gate_id'] for r in log if r.get('cosmetic_risk')}

unresolved = {gid: v for gid, v in roll.items()
              if not v['tier1_hit'] and not v['tier2_hits'] and gid not in cosmetic}
print(f'unresolved non-cosmetic pool: {len(unresolved)}')

by_op = defaultdict(lambda: {'map': [], 'none': []})
for gid, v in unresolved.items():
    by_op[v['operator']][v['evidence']].append(gid)

rng = random.Random(12)
pairs = []
for op in sorted(by_op, key=lambda o: -min(len(by_op[o]['map']), len(by_op[o]['none']))):
    g, u = by_op[op]['map'], by_op[op]['none']
    k = min(len(g), len(u))
    rng.shuffle(g)
    rng.shuffle(u)
    for i in range(k):
        pairs.append({'operator': op, 'guided': g[i], 'unguided': u[i]})
    if len(pairs) >= 15:
        pairs = pairs[:15]
        break

print(f'matched pairs: {len(pairs)}')
if len(pairs) < 15:
    print(f'WARNING: only {len(pairs)} pairs available — brief target is 15')

positions = []
for i, p in enumerate(pairs):
    positions.append({'position': 2 * i, 'arm': 'guided', 'gate_id': p['guided'], 'operator': p['operator'],
                      'source': roll[p['guided']]['source'], 'module': roll[p['guided']]['module']})
    positions.append({'position': 2 * i + 1, 'arm': 'unguided', 'gate_id': p['unguided'], 'operator': p['operator'],
                      'source': roll[p['unguided']]['source'], 'module': roll[p['unguided']]['module']})
# seeded interleaved order: shuffle pairs, keep within-pair adjacent-but-random-arm-first
order = []
idx = list(range(len(pairs)))
rng.shuffle(idx)
pos = 0
out_positions = []
for pi in idx:
    arms = ['guided', 'unguided']
    rng.shuffle(arms)
    for a in arms:
        entry = {'position': pos, 'arm': a, 'operator': pairs[pi]['operator'],
                 'gate_id': pairs[pi][a], 'source': roll[pairs[pi][a]]['source'],
                 'module': roll[pairs[pi][a]]['module'], 'pair': pi}
        out_positions.append(entry)
        pos += 1

freeze = {'seed': 12, 'n_pairs': len(pairs), 'positions': out_positions,
          'window_minutes': 8, 'min_strategies': 3,
          'source': 'census unresolved, cosmetic-excluded, operator-matched'}
json.dump(freeze, open(os.path.join(ROOT, 'data/generalise_v4/agent_tier_freeze.json'), 'w'), indent=1)
print('freeze written: data/generalise_v4/agent_tier_freeze.json')
for e in out_positions[:8]:
    print(f"  pos{e['position']:02d} [{e['arm'][:1]}] {e['operator'][:28]:28s} {e['source'][:52]}")
print('  ...')
