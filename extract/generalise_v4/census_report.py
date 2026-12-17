"""Brief 12 C3 + D1: census report and the powered automated comparison.

Reads census_log.jsonl / census_rollup.json and produces:
- per-operator, per-discipline, per-module outcome rates (C3)
- per-witness refutation counts and smallest-witness-per-family (C3)
- the guided-vs-unguided comparison: one-sided Fisher (pre-registered direction),
  two-sided Fisher alongside, and CMH stratified by operator (D1, method frozen
  in analysis_plan.json)
"""
import json
import os
import sys
from math import comb

sys.stdout.reconfigure(encoding='utf-8', errors='replace')
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))


def load():
    log = [json.loads(l) for l in open(os.path.join(ROOT, 'data/generalise_v4/census_log.jsonl'), encoding='utf-8')]
    roll = json.load(open(os.path.join(ROOT, 'data/generalise_v4/census_rollup.json'), encoding='utf-8'))
    pool = [json.loads(l) for l in open(os.path.join(ROOT, 'data/generalise_v4/census_pool.jsonl'), encoding='utf-8')]
    return log, roll, pool


def outcomes(roll, pool):
    """Per-candidate outcome at this stage: already_general (tier1 hit),
    refuted_tier2, cosmetic_risk/degenerate_risk overrides, else unresolved."""
    out = {}
    for gid, v in roll.items():
        if v['tier1_hit']:
            oc = 'already_general'
        elif v['tier2_hits']:
            oc = 'refuted_tier2'
        else:
            oc = 'unresolved'
        scope = 'tier2_in_scope' if v.get('n_tier2_blocks', 0) > 0 else 'tier2_out_of_scope'
        out[gid] = {**v, 'outcome': oc, 'tier2_scope': scope}
    return out


def fisher_one_sided(a, b, c, d):
    """Table [[a,b],[c,d]] rows guided/unguided, cols resolved/unresolved.
    One-sided p for guided resolving LESS (pre-registered direction)."""
    n_g = a + b
    n_u = c + d
    tot = a + c
    if n_g + n_u == 0 or tot == 0 or tot == n_g + n_u:
        return 1.0

    def hyp(x):
        if not (0 <= tot - x <= n_u):
            return 0.0
        return comb(n_g, x) * comb(n_u, tot - x) / comb(n_g + n_u, tot)
    return min(1.0, sum(hyp(x) for x in range(0, a + 1)))


def fisher_two_sided(a, b, c, d):
    n_g, n_u = a + b, c + d
    tot = a + c
    if tot == 0 or tot == n_g + n_u:
        return 1.0

    def hyp(x):
        if not (0 <= tot - x <= n_u):
            return 0.0
        return comb(n_g, x) * comb(n_u, tot - x) / comb(n_g + n_u, tot)
    p_obs = hyp(a)
    return min(1.0, sum(hyp(x) for x in range(0, tot + 1) if hyp(x) <= p_obs * 1.000001))


def cmh(strata):
    """Cochran-Mantel-Haenszel across operator strata. Each stratum:
    [[a,b],[c,d]] guided/unguided x resolved/unresolved."""
    num = den1 = den2 = 0.0
    for a, b, c, d in strata:
        n = a + b + c + d
        if n == 0 or (a + b) == 0 or (c + d) == 0:
            continue
        r1, r2, c1 = a + b, c + d, a + c
        e_a = r1 * c1 / n
        num += (a - e_a)
        var = r1 * r2 * c1 * (n - c1) / (n * n * (n - 1)) if n > 1 else 0
        den1 += var
    if den1 == 0:
        return None, None
    chi2 = num * num / den1
    # normal approx p-value (two-sided) via erfc
    from math import erfc, sqrt
    z = abs(num) / sqrt(den1)
    p = erfc(z / sqrt(2))
    return chi2, p


def main():
    log, roll, pool = load()
    oc = outcomes(roll, pool)
    cosmetic = {p['gate_id'] for p in pool if p.get('cosmetic_risk')}

    # C3 tables
    def rate_table(keyfn):
        table = {}
        for gid, v in oc.items():
            k = keyfn(v)
            table.setdefault(k, {'already_general': 0, 'refuted_tier2': 0, 'unresolved': 0})
            table[k][v['outcome']] += 1
        return table

    by_op = rate_table(lambda v: v['operator'])
    by_group = rate_table(lambda v: v.get('group', '?'))
    by_mod = rate_table(lambda v: v.get('module', '?'))

    # per-witness refutation counts
    wit_count = {}
    smallest = {}
    for row in log:
        if row['result'] == 'hit' and row['block'].startswith('TIER2'):
            w = row['witness']
            wit_count[w] = wit_count.get(w, 0) + 1
            fam = row['operator']
            smallest.setdefault(fam, {})
            smallest[fam][w] = smallest[fam].get(w, 0) + 1

    # D1 comparison — exclude cosmetic_risk per the frozen plan
    def cell(v):
        res = v['outcome'] in ('already_general', 'refuted_tier2')
        return res
    table = {'guided': [0, 0], 'unguided': [0, 0]}
    for gid, v in oc.items():
        if gid in cosmetic:
            continue
        grp = 'guided' if v['evidence'] == 'map' else 'unguided'
        table[grp][0 if cell(v) else 1] += 1
    (a, b), (c, d) = table['guided'], table['unguided']
    p1 = fisher_one_sided(a, b, c, d)
    p2 = fisher_two_sided(a, b, c, d)

    # CMH by operator
    strata_map = {}
    for gid, v in oc.items():
        if gid in cosmetic:
            continue
        grp = 0 if v['evidence'] == 'map' else 1
        res = 0 if cell(v) else 1
        strata_map.setdefault(v['operator'], [[0, 0], [0, 0]])
        strata_map[v['operator']][grp][res] += 1
    strata = [tuple(map(tuple, s)) for s in strata_map.values()]
    chi2, cmh_p = cmh([(s[0][0], s[0][1], s[1][0], s[1][1]) for s in strata_map.values()])

    report = {
        'n_candidates': len(oc),
        'tier2_scope': {'in_scope': sum(1 for v in oc.values() if v['tier2_scope'] == 'tier2_in_scope'),
                        'out_of_scope': sum(1 for v in oc.values() if v['tier2_scope'] == 'tier2_out_of_scope')},
        'outcome_census': {k: sum(1 for v in oc.values() if v['outcome'] == k)
                           for k in ('already_general', 'refuted_tier2', 'unresolved')},
        'cosmetic_excluded': len(cosmetic),
        'by_operator': by_op,
        'by_group': by_group,
        'by_module': by_mod,
        'per_witness_refutations': wit_count,
        'smallest_witness_per_family': {k: v for k, v in smallest.items()},
        'comparison': {
            'table_guided_resolved_unresolved': [a, b],
            'table_unguided_resolved_unresolved': [c, d],
            'fisher_one_sided_prereg': p1,
            'fisher_two_sided': p2,
            'cmh_chi2': chi2, 'cmh_p': cmh_p,
            'n_guided': a + b, 'n_unguided': c + d,
        },
    }
    open(os.path.join(ROOT, 'data/generalise_v4/census_report.json'), 'w', encoding='utf-8').write(
        json.dumps(report, indent=1, ensure_ascii=False))
    print(json.dumps(report['outcome_census'], indent=1))
    print('comparison:', json.dumps(report['comparison'], indent=1)[:400])
    print('report written')


if __name__ == '__main__':
    main()
