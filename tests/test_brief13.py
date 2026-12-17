"""Brief 13 harness tests: hash chain, computed elapsed, window floor, snapshots,
refused early end, frozen order, immutability of positions 0-1."""
import json
import os
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = os.path.join(ROOT, 'data', 'generalise_v5')
LOG = os.path.join(DATA, 'agent_log.jsonl')
sys.path.insert(0, os.path.join(ROOT, 'extract', 'generalise_v5'))


def test_hash_chain_intact():
    if not os.path.exists(LOG):
        return
    import harness
    ok, n = harness.verify_chain()
    assert ok, f'hash chain broken at line {n}'


def test_elapsed_times_computed_not_typed():
    """every end record's elapsed_s must equal end epoch minus start epoch
    within rounding — computed, never typed in."""
    if not os.path.exists(LOG):
        return
    starts, ends = {}, []
    for line in open(LOG, encoding='utf-8'):
        rec = json.loads(line)
        if rec.get('event') == 'start':
            starts[rec['seq']] = rec['epoch']
        elif rec.get('event') == 'end':
            ends.append(rec)
    for e in ends:
        if e['seq'] not in starts:
            continue
        true_elapsed = e['epoch'] - starts[e['seq']]
        assert abs(e['elapsed_s'] - true_elapsed) < 2.0, (
            f"pos{e['seq']}: elapsed_s {e['elapsed_s']} != computed {true_elapsed:.1f}")
        assert abs(e['elapsed_s'] - (e['epoch'] - e['start_epoch'])) < 2.0


def test_unresolved_windows_meet_floor():
    if not os.path.exists(LOG):
        return
    for line in open(LOG, encoding='utf-8'):
        rec = json.loads(line)
        if rec.get('event') == 'end' and not rec.get('resolved'):
            assert rec['elapsed_s'] >= 480 - 2, (
                f"pos{rec['seq']}: unresolved window {rec['elapsed_s']}s under the 480s floor")


def test_noncursory_unresolved_has_snapshots():
    if not os.path.exists(LOG):
        return
    for line in open(LOG, encoding='utf-8'):
        rec = json.loads(line)
        if rec.get('event') == 'end' and not rec.get('resolved') and not rec.get('cursory'):
            assert rec['n_snapshots'] >= 3, (
                f"pos{rec['seq']}: non-cursory unresolved with only {rec['n_snapshots']} snapshots")


def test_final_file_hash_matches_log():
    if not os.path.exists(LOG):
        return
    import hashlib
    for line in open(LOG, encoding='utf-8'):
        rec = json.loads(line)
        if rec.get('event') != 'end':
            continue
        fp = os.path.join(ROOT, 'lean', 'generalise_v5', 'agent', f"pos{rec['seq']:03d}.lean")
        if os.path.exists(fp):
            h = hashlib.sha256(open(fp, 'rb').read()).hexdigest()
            assert h == rec['file_sha256'], (
                f"pos{rec['seq']}: attempt file modified after window close")


def test_positions_in_frozen_order():
    if not os.path.exists(LOG):
        return
    seqs = []
    for line in open(LOG, encoding='utf-8'):
        rec = json.loads(line)
        if rec.get('event') == 'start':
            seqs.append(rec['seq'])
    assert seqs == sorted(seqs), f'positions out of frozen order: {seqs}'
    assert all(s >= 2 for s in seqs), 'positions 0-1 may not be re-run'


def test_positions_01_unchanged():
    """positions 0 and 1 stand as recorded in the Brief 12 log."""
    b12 = os.path.join(ROOT, 'data', 'generalise_v4', 'agent_log.jsonl')
    if not os.path.exists(b12):
        return
    n01 = sum(1 for line in open(b12, encoding='utf-8')
              if json.loads(line).get('seq') in (0, 1) and json.loads(line).get('event') == 'end')
    assert n01 == 2, 'positions 0-1 end records changed or missing'


def test_harness_refuses_early_end_fixture(tmp_path):
    """the harness must refuse to close an unresolved window younger than 480s."""
    env = dict(os.environ)
    env['G5_DATA'] = str(tmp_path / 'data')
    env['G5_AGENT_DIR'] = str(tmp_path / 'agent')
    env['PYTHONIOENCODING'] = 'utf-8'
    os.makedirs(env['G5_DATA'], exist_ok=True)
    os.makedirs(env['G5_AGENT_DIR'], exist_ok=True)
    r = subprocess.run([sys.executable, os.path.join(ROOT, 'extract', 'generalise_v5', 'harness.py'),
                        'start', '2'], capture_output=True, text=True, env=env, cwd=ROOT)
    assert 'WINDOW OPEN' in r.stdout
    # the end command compiles the template (imports-only) then must REFUSE
    r = subprocess.run([sys.executable, os.path.join(ROOT, 'extract', 'generalise_v5', 'harness.py'),
                        'end', '2'], capture_output=True, text=True, env=env, cwd=ROOT,
                       timeout=300)
    assert 'REFUSED' in r.stdout, f'no refusal: {r.stdout[-300:]}'
    assert r.returncode == 2, f'refusal exit code must be 2, got {r.returncode}'


def test_earlier_frozen_outputs_unchanged():
    """brief-12 frozen outputs reproduce byte for byte (modulo line endings)."""
    for path, tag in [('data/generalise_v4/calibration.json', 'brief-12-freeze-tier2'),
                      ('data/generalise_v4/agent_arms.jsonl', 'brief-12-freeze-agent')]:
        r = subprocess.run(['git', 'show', f'{tag}:{path}'], capture_output=True, cwd=ROOT)
        if r.returncode != 0:
            continue
        current = open(os.path.join(ROOT, path), 'rb').read()
        assert r.stdout.replace(b'\r\n', b'\n') == current.replace(b'\r\n', b'\n'), (
            f'{path} differs from its freeze commit')
