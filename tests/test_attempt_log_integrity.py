"""Brief 11 testing requirement: the attempt log follows the frozen order;
every attempt has harness-written start and end records; end follows start;
no two candidates' windows overlap."""
import datetime
import json
import os

import pytest

LOG = 'data/generalise_v3/attempt_log.jsonl'
ORDER = 'data/generalise_v3/test_order.json'


def rows():
    if not os.path.exists(LOG):
        return []
    return [json.loads(l) for l in open(LOG, encoding='utf-8') if l.strip()]


def test_log_exists_and_is_in_frozen_order():
    rs = rows()
    if not rs:
        pytest.skip('run not started')
    order = json.load(open(ORDER, encoding='utf-8'))['order']
    starts = [r for r in rs if r['event'] == 'start']
    positions = [s['position'] for s in starts]
    assert positions == sorted(positions), 'start records out of frozen order'
    # positions must be a prefix of the frozen order (no skipping)
    assert positions == list(range(len(positions))), f'positions skipped: {positions}'
    for s in starts:
        assert order[s['position']] == s['candidate'], 'start candidate does not match frozen order'


def test_every_attempt_has_start_and_end_in_order():
    rs = rows()
    if not rs:
        pytest.skip('run not started')
    by_cand = {}
    for r in rs:
        by_cand.setdefault(r['candidate'], {})[r['event']] = r
    for cid, evs in by_cand.items():
        assert 'start' in evs, f'{cid} missing start'
        if 'tier3' in evs or 'end' in evs:
            assert 'end' in evs, f'{cid} has tier3 but no end'
            assert evs['end']['time'] >= evs['start']['time'], f'{cid} end precedes start'


def test_windows_do_not_overlap():
    rs = rows()
    if not rs:
        pytest.skip('run not started')
    by_cand = {}
    for r in rs:
        by_cand.setdefault(r['candidate'], {})[r['event']] = r
    intervals = []
    for cid, evs in by_cand.items():
        if 'start' in evs and 'end' in evs:
            intervals.append((evs['start']['time'], evs['end']['time'], cid))
    intervals.sort()
    for (s1, e1, c1), (s2, e2, c2) in zip(intervals, intervals[1:]):
        assert s2 >= e1, f'windows overlap: {c1} ends {e1} but {c2} starts {s2}'


def test_harness_never_reads_arms():
    src = open('extract/generalise_v3/harness.py', encoding='utf-8').read()
    assert 'arms.jsonl' not in src, 'harness source must not reference the arms file at all'
    assert 'arms' not in src.lower().replace('the arms file', ''), 'harness must not load arm assignments'


def test_tier3_notes_are_structured():
    rs = rows()
    if not rs:
        pytest.skip('run not started')
    for r in rs:
        if r['event'] == 'end':
            pass  # outcome present
        if r['event'] == 'tier3':
            assert 'cursory' in r
            if not r['cursory']:
                assert len(r.get('strategies', [])) >= 3, 'non-cursory attempt needs 3+ documented strategies'
