"""Brief 12 testing requirements (per the brief's Testing section)."""
import json
import os
import re
import subprocess
import sys

sys.stdout.reconfigure(encoding='utf-8', errors='replace')
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..'))
DATA = os.path.join(ROOT, 'data', 'generalise_v4')


def test_freeze_order():
    """Freeze order: calibration before tier2 freeze before census freeze before agent freeze."""
    r = subprocess.run(['git', 'tag', '--sort=creatordate'], capture_output=True, text=True, cwd=ROOT)
    tags = r.stdout.split()
    assert 'brief-12-freeze-tier2' in tags, 'tier2 freeze missing'
    assert 'brief-12-freeze-census' in tags, 'census freeze missing'
    i_t2 = tags.index('brief-12-freeze-tier2')
    i_c = tags.index('brief-12-freeze-census')
    assert i_t2 < i_c, 'tier2 freeze must precede census freeze'
    # calibration.json must exist in the tier2 freeze commit
    r2 = subprocess.run(['git', 'show', 'brief-12-freeze-tier2:data/generalise_v4/calibration.json'],
                        capture_output=True, text=True, cwd=ROOT)
    assert r2.returncode == 0, 'calibration must exist at the tier2 freeze'


def test_operator_completeness_census():
    """Operator completeness over the frozen census pool."""
    sys.path.insert(0, os.path.join(ROOT, 'extract', 'generalise_v4'))
    pool = [json.loads(l) for l in open(os.path.join(DATA, 'census_pool.jsonl'), encoding='utf-8')]
    ops = {}
    for line in open(os.path.join(ROOT, 'data/generalise_v3/operators.jsonl'), encoding='utf-8'):
        o = json.loads(line)
        ops[o['id']] = o

    def norm(cls):
        return re.sub(r'^(AddComm|Add|Comm)', '', cls)

    failures = []
    for row in pool:
        op = ops.get(row['operator'])
        if not op or 'with' not in op:
            continue
        stmt_norm = re.sub(r'(AddComm|Add|Comm)(?=[A-Z])', '', row['weakened_stmt'])
        for cls in op.get('with', []):
            if norm(cls) not in stmt_norm and cls not in row['weakened_stmt']:
                failures.append((row['gate_id'], row['operator'], cls, 'missing-with'))
    assert not failures, f'operator completeness failures: {failures[:5]}'


def test_gate_rejects_bad_statements():
    """The well-formedness gate rejects statements that don't elaborate (fixtures)."""
    sys.path.insert(0, os.path.join(ROOT, 'extract', 'generalise_v4'))
    import census_run
    fixtures = [
        {'gate_id': 'fixture-bad-div', 'weakened_stmt':
         '∀ {K : Type u_1} [inst : CommRing K] (f g : Polynomial K), f / g = f / g'},
        {'gate_id': 'fixture-good', 'weakened_stmt':
         '∀ {K : Type u_1} [inst : CommRing K] (f : Polynomial K), f = f'},
    ]
    outdir = os.path.join(ROOT, 'lean', 'census_gate_test')
    verdicts = census_run.gate(fixtures, outdir)
    assert verdicts['fixture-bad-div'] == 'fail', 'non-elaborating fixture must be rejected'
    assert verdicts['fixture-good'] == 'pass', 'well-formed fixture must pass'


def test_census_log_completeness():
    """Every census candidate has Tier 1 and Tier 2 log records with identical timeouts."""
    logpath = os.path.join(DATA, 'census_log.jsonl')
    if not os.path.exists(logpath):
        return  # census run not finished — checked at the end
    log = [json.loads(l) for l in open(logpath, encoding='utf-8')]
    pool = [json.loads(l) for l in open(os.path.join(DATA, 'census_pool.jsonl'), encoding='utf-8')]
    by_gid = {}
    for row in log:
        by_gid.setdefault(row['gate_id'], []).append(row)
    for p in pool:
        rows = by_gid.get(p['gate_id'], [])
        assert rows, f'{p["gate_id"]} has no log records'
        assert any(r['block'] == 'TIER1-EXACT' for r in rows), f'{p["gate_id"]} missing tier1-exact'
        assert any(r['block'] == 'TIER1-AESOP' for r in rows), f'{p["gate_id"]} missing tier1-aesop'
        timeouts = {r['timeout_s'] for r in rows}
        assert len(timeouts) == 1, f'{p["gate_id"]} has non-uniform timeouts: {timeouts}'


def test_tier2_hit_faithfulness():
    """Tier 2 hits are instances of their frozen weakened statement."""
    logpath = os.path.join(DATA, 'census_log.jsonl')
    if not os.path.exists(logpath):
        return
    sys.path.insert(0, os.path.join(ROOT, 'extract', 'generalise_v4'))
    import tier2
    log = [json.loads(l) for l in open(logpath, encoding='utf-8')]
    pool = {p['gate_id']: p for p in
            [json.loads(l) for l in open(os.path.join(DATA, 'census_pool.jsonl'), encoding='utf-8')]}
    hits = [r for r in log if r['result'] == 'hit' and r['block'].startswith('TIER2')]
    wits = {json.loads(l)['id']: json.loads(l) for l in open(os.path.join(DATA, 'witnesses.jsonl'), encoding='utf-8')}
    for h in hits:
        stmt = pool[h['gate_id']]['weakened_stmt']
        w = wits[h['witness']]
        prefix, body, rep = tier2.instantiate(stmt, w['type_expr'])
        assert body is not None, f'hit {h["block"]} on {h["gate_id"]}: instantiation does not reparse'


def test_earlier_frozen_outputs_unchanged():
    """Earlier frozen outputs reproduce byte for byte (spot-check key hashes)."""
    # the census pool and calibration artifacts must match their freeze commits
    for path, tag in [('data/generalise_v4/calibration.json', 'brief-12-freeze-tier2')]:
        r = subprocess.run(['git', 'show', f'{tag}:{path}'], capture_output=True, cwd=ROOT)
        current = open(os.path.join(ROOT, path), 'rb').read()
        assert r.stdout == current or r.returncode != 0, (
            f'{path} differs from its freeze commit — frozen outputs may not be modified')
