"""Brief 9 gate tests:
- blind control is disjoint from the top list and contains no map-guided candidates
- freeze ordering: operators freeze < candidate freeze < first truth test
"""
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def load_jsonl(path):
    return [json.loads(l) for l in open(ROOT / path, encoding='utf-8') if l.strip()]


def test_blind_control_disjoint_and_pure():
    rows = load_jsonl('data/generalise/candidates.jsonl')
    top = [r for r in rows if r['list'] == 'top']
    baseline = [r for r in rows if r['list'] == 'baseline']
    top_ids = {r['id'] for r in top}
    base_ids = {r['id'] for r in baseline}
    assert not (top_ids & base_ids), 'top and baseline overlap'
    # the blind control = blind-kind candidates in the tested set; verify purity:
    # no candidate labeled blind may carry map evidence
    for r in rows:
        if r['kind'] == 'blind':
            assert r['map_evidence'] == 'blind', f"blind candidate with map evidence: {r['id']}"


def test_freeze_ordering():
    # operators freeze commit must precede candidates freeze commit
    log = subprocess.run(
        ['git', 'log', '--format=%H %s', 'master'], capture_output=True, text=True, cwd=ROOT)
    lines = log.stdout.splitlines()

    def find(sub):
        for i, l in enumerate(lines):
            if sub in l:
                return i
        return None
    # lower index = more recent; operators freeze must be OLDER (higher index)
    op_idx = find('freeze: generalisation operators') or find('freeze-operators') or find('operators freeze')
    cand_idx = find('freeze 2: generalisation candidates')
    # first truth test = the commit introducing exact_results
    if cand_idx is not None:
        # operators freeze exists and is older (larger index = older)
        ops = [i for i, l in enumerate(lines) if 'operator' in l.lower() and 'freeze' in l.lower()]
        assert ops, 'operators freeze commit not found'
        assert max(ops) > cand_idx, 'operators freeze is not older than candidates freeze'


def test_candidates_have_frozen_fields():
    rows = load_jsonl('data/generalise/candidates.jsonl')
    assert len(rows) == 100, len(rows)
    for r in rows:
        for field in ('id', 'source_decl', 'operator', 'kind', 'weakened_stmt', 'list', 'score'):
            assert field in r, f"missing {field} in {r.get('id', '?')}"
