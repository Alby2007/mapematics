"""Brief 10 B3/B4/B5: freeze construction for generalisation v2.

Builds, from the gated candidate pool, IN THIS ORDER and before any truth test:
  1. guided arm: top 60 map-evidence candidates by the pre-registered ranking formula;
  2. blind arm: 60 no-evidence candidates, stratified by operator to match the guided
     operator mix as far as the pool allows, seeded random among ties;
  3. arms.jsonl (separate; the testing harness never reads it);
  4. the interleaved test order of all 120 candidates, shuffled with recorded seed;
  5. the pre-registered testing protocol and analysis plan.

RANKING FORMULA (pre-registered): score = 2 if the operator is a statement-rewriting
operator (rw-*) else 1, plus 2 if the source is a direct alignment realization,
plus 1/(1+module_count) where module_count is the number of already-selected
candidates from the same module (diversity pressure, tie-broken by candidate id).
"""
import json
import random
import sys
from collections import Counter
from pathlib import Path

sys.stdout.reconfigure(encoding='utf-8', errors='replace')

SEED = 20261217
ARM_SIZE = 60
CAP_PER_MODULE_OP = 5

CANDS = [json.loads(l) for l in open('data/generalise_v2/candidates_ordered.jsonl', encoding='utf-8')]
PASS = [c for c in CANDS if c.get('gate') == 'pass']


def trivially_unchanged(c):
    import re
    return re.sub(r'\s+', '', c['weakened_stmt']) == re.sub(r'\s+', '', c['orig_stmt'])


def rank_key(c, module_counts):
    op_score = 2 if c['operator'].startswith('rw-') else 1
    real_score = 2 if c.get('evidence') == 'map' else 0
    diversity = 1.0 / (1 + module_counts.get((c['module'], c['operator']), 0))
    return (-(op_score + real_score), -diversity, c['id'])


def build():
    rng = random.Random(SEED)
    pool = [c for c in PASS if not trivially_unchanged(c)]
    guided_pool = [c for c in pool if c['evidence'] == 'map']
    blind_pool = [c for c in pool if c['evidence'] != 'map']
    print(f'gated nontrivial pool: {len(pool)} (guided-eligible {len(guided_pool)}, blind-eligible {len(blind_pool)})')

    # guided arm: ranked, cap-enforced
    module_counts = Counter()
    guided = []
    for c in sorted(guided_pool, key=lambda c: rank_key(c, module_counts)):
        if len(guided) >= ARM_SIZE:
            break
        key = (c['module'], c['operator'])
        if module_counts[key] >= CAP_PER_MODULE_OP:
            continue
        module_counts[key] += 1
        guided.append(c)

    # blind arm: stratified by the guided operator mix, seeded random within strata
    guided_ops = Counter(c['operator'] for c in guided)
    blind = []
    blind_counts = Counter()
    blind_by_op = {}
    for c in blind_pool:
        blind_by_op.setdefault(c['operator'], []).append(c)
    for op in blind_by_op:
        rng.shuffle(blind_by_op[op])
    for op, want in guided_ops.items():
        for c in blind_by_op.get(op, []):
            if len([b for b in blind if b['operator'] == op]) >= want:
                break
            key = (c['module'], c['operator'])
            if blind_counts[key] >= CAP_PER_MODULE_OP:
                continue
            blind_counts[key] += 1
            blind.append(c)
    # fill remaining slots from any operator, seeded random
    if len(blind) < ARM_SIZE:
        rest = [c for c in blind_pool if c not in blind]
        rng.shuffle(rest)
        for c in rest:
            if len(blind) >= ARM_SIZE:
                break
            key = (c['module'], c['operator'])
            if blind_counts[key] >= CAP_PER_MODULE_OP:
                continue
            blind_counts[key] += 1
            blind.append(c)
    blind = blind[:ARM_SIZE]

    print(f'guided arm: {len(guided)}, blind arm: {len(blind)}')
    print('guided ops:', dict(Counter(c["operator"] for c in guided)))
    print('blind ops:', dict(Counter(c["operator"] for c in blind)))

    # arms file — the testing harness never reads this
    with open('data/generalise_v2/arms.jsonl', 'w', encoding='utf-8', newline='\n') as f:
        for c in guided:
            f.write(json.dumps({'id': c['id'], 'arm': 'guided'}, ensure_ascii=False) + '\n')
        for c in blind:
            f.write(json.dumps({'id': c['id'], 'arm': 'blind'}, ensure_ascii=False) + '\n')

    # candidate freeze: union, no arm labels
    allc = {c['id']: c for c in guided + blind}
    with open('data/generalise_v2/candidates.jsonl', 'w', encoding='utf-8', newline='\n') as f:
        for cid in sorted(allc):
            f.write(json.dumps(allc[cid], ensure_ascii=False) + '\n')

    # interleaved test order, seeded, written at freeze time
    ids = sorted(allc)
    rng2 = random.Random(SEED + 1)
    rng2.shuffle(ids)
    with open('data/generalise_v2/test_order.json', 'w', encoding='utf-8') as f:
        json.dump({'seed': SEED + 1, 'order': ids}, f, indent=1)

    # pre-registered protocol + analysis plan
    plan = {
        'seed': SEED,
        'arm_size': ARM_SIZE,
        'cap_per_module_operator': CAP_PER_MODULE_OP,
        'pipeline_per_candidate': [
            'exact? against pinned mathlib (uniform, automated)',
            'aesop (uniform, automated)',
            'one agent attempt with a fixed 10-minute budget (proof or counterexample), '
            'in the frozen interleaved order, logged with start and end times; '
            'the agent works from candidate ids and statements only, never arm labels',
        ],
        'censoring': ('if time runs out, stop at a position in the shared order and record it; '
                      'censoring then hits both arms equally'),
        'outcomes': ['already_general', 'generalisation_proved', 'trivial', 'degenerate',
                     'equivalent_by_wedderburn', 'refuted', 'open', 'not_testable'],
        'primary_metric': ('rate of non-trivial resolutions (generalisation_proved + refuted + '
                           'already_general) per arm among attempted candidates, one-sided Fisher '
                           'exact test, also stratified by operator'),
        'triviality_rule': ('a proved candidate whose proof is a direct application of one or two '
                            'existing lemmas or structure fields is labelled trivial and excluded '
                            'from the numerator'),
        'degeneracy_rule': ('a finite-drop proof that works only because Nat.card of an infinite '
                            'type is 0 is degenerate, not generalisation_proved'),
        'null_acceptable': True,
    }
    with open('data/generalise_v2/analysis_plan.json', 'w', encoding='utf-8') as f:
        json.dump(plan, f, ensure_ascii=False, indent=1)
    print('freeze artifacts written: candidates.jsonl, arms.jsonl, test_order.json, analysis_plan.json')


if __name__ == '__main__':
    build()
