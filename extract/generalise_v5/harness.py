"""Brief 13 A2: enforced agent-tier harness — state in files, hash-chained log.

The harness, not the agent, decides when an attempt may end:

  start <seq>  — writes a start record (wall-clock, hash chain), creates the
                 attempt file from the template with the frozen weakened statement
  end <seq>    — compiles the attempt file itself, decides the outcome, REFUSES
                 to close an unresolved attempt younger than 480 seconds,
                 records everything computed (never typed in), extends the chain
  snapshot <seq> — copies the attempt file into snapshots/ if changed (poller
                 calls this every 30 s; the agent may call it too)
  status <seq> — prints the current window state

The agent never writes the log directly. Log: data/generalise_v5/agent_log.jsonl
"""
import datetime
import hashlib
import json
import os
import re
import subprocess
import sys
import time

sys.stdout.reconfigure(encoding='utf-8', errors='replace')
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
DATA = os.environ.get('G5_DATA', os.path.join(ROOT, 'data', 'generalise_v5'))
LOG = os.path.join(DATA, 'agent_log.jsonl')
ARMS = os.path.join(ROOT, 'data', 'generalise_v4', 'agent_arms.jsonl')
AGENT_DIR = os.environ.get('G5_AGENT_DIR', os.path.join(ROOT, 'lean', 'generalise_v5', 'agent'))
SNAP_DIR = os.path.join(AGENT_DIR, 'snapshots')
LEAN_DIR = os.path.join(ROOT, 'lean')
LAKE = os.path.join(ROOT, '.tools', 'elan-home', 'bin', 'lake.exe')
ELAN_HOME = os.path.join(ROOT, '.tools', 'elan-home')

WINDOW_S = 480
COMPILE_TIMEOUT = 240

os.makedirs(DATA, exist_ok=True)
os.makedirs(AGENT_DIR, exist_ok=True)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def last_log_line():
    if not os.path.exists(LOG):
        return None
    lines = open(LOG, 'rb').read().splitlines()
    return lines[-1] if lines else None


def append_log(rec):
    prev = last_log_line()
    rec['prev_hash'] = sha(prev) if prev else 'genesis'
    line = json.dumps(rec, ensure_ascii=False)
    with open(LOG, 'a', encoding='utf-8', newline='\n') as f:
        f.write(line + '\n')
    return line


def verify_chain():
    if not os.path.exists(LOG):
        return True, 0
    lines = open(LOG, 'rb').read().splitlines()
    for i, raw in enumerate(lines):
        rec = json.loads(raw)
        if i == 0:
            if rec.get('prev_hash') != 'genesis':
                return False, i
        else:
            if rec.get('prev_hash') != sha(lines[i - 1]):
                return False, i
    return True, len(lines)


def arms():
    return [json.loads(l) for l in open(ARMS, encoding='utf-8')]


def pos_paths(seq):
    return (os.path.join(AGENT_DIR, f'pos{seq:03d}.lean'),
            os.path.join(SNAP_DIR, f'pos{seq:03d}'))


def current_state(seq):
    """Read the log and reconstruct the window state for seq."""
    if not os.path.exists(LOG):
        return None
    state = None
    for line in open(LOG, encoding='utf-8'):
        rec = json.loads(line)
        if rec.get('seq') != seq and not (rec.get('seq') == f'{seq}'):
            continue
        if rec['event'] == 'start':
            state = {'start': rec, 'end': None}
        elif rec['event'] == 'end' and state:
            state['end'] = rec
    return state


TEMPLATE = """import Mathlib
open Polynomial

-- Brief 13 agent tier, position {seq} [{arm}]
-- source: {source}
-- operator: {operator}
-- frozen weakened statement:
--   {stmt_oneline}
--
-- RESOLUTION CONTRACT (read before editing):
-- * to resolve by PROOF: define  theorem pos{seq}_proof : <the frozen statement
--   exactly> := by ...   with no sorry anywhere in the file
-- * to resolve by REFUTATION: define  theorem pos{seq}_refutation : ¬ <the frozen
--   statement instantiated at a concrete structure> := by ...  where the structure
--   satisfies every typeclass hypothesis of the frozen statement; no sorry
-- * the harness compiles this file itself and decides; anything else is unresolved
-- * edit this file in place; the snapshotter records versions while the window is open

-- example skeleton (delete or replace):
-- theorem pos{seq}_refutation : ¬ True := by sorry

"""


def start(seq):
    a = arms()
    if seq >= len(a):
        print(f'ERROR: no position {seq} in frozen arms (max {len(a) - 1})')
        sys.exit(1)
    st = current_state(seq)
    if st and st.get('end') is None:
        print(f'ERROR: position {seq} already has an open window (started {st["start"]["ts"]})')
        sys.exit(1)
    if st and st.get('end') is not None:
        print(f'ERROR: position {seq} is already closed — positions may not be re-run')
        sys.exit(1)
    p = a[seq]
    fp, snapdir = pos_paths(seq)
    os.makedirs(snapdir, exist_ok=True)
    stmt1 = ' '.join(p['weakened_stmt'].split())
    if not os.path.exists(fp):
        open(fp, 'w', encoding='utf-8', newline='\n').write(TEMPLATE.format(
            seq=seq, arm=p['arm'], source=p['source'], operator=p['operator'], stmt_oneline=stmt1))
    rec = {'seq': seq, 'event': 'start', 'arm': p['arm'], 'gate_id': p['gate_id'],
           'source': p['source'], 'operator': p['operator'],
           'ts': datetime.datetime.now(datetime.timezone.utc).isoformat(),
           'epoch': time.time()}
    line = append_log(rec)
    print(f'WINDOW OPEN pos{seq} [{p["arm"]}] {p["source"]}')
    print(f'frozen stmt: {stmt1[:180]}')
    print(f'attempt file: lean/generalise_v5/agent/pos{seq:03d}.lean')
    print(f'earliest close for unresolved: {WINDOW_S}s — the harness enforces it')


def compile_attempt(fp):
    env = dict(os.environ)
    env['ELAN_HOME'] = ELAN_HOME
    relpath = os.path.relpath(fp, LEAN_DIR)
    t0 = time.time()
    try:
        p = subprocess.run([LAKE, 'env', 'lean', '-D', 'maxErrors=1000000', relpath],
                           capture_output=True, text=True, encoding='utf-8', errors='replace',
                           timeout=COMPILE_TIMEOUT, env=env, cwd=LEAN_DIR)
        out = (p.stdout or '') + (p.stderr or '')
        to = False
    except subprocess.TimeoutExpired:
        out = 'TIMEOUT'
        to = True
    return out, time.time() - t0, to


def decide_outcome(fp, out, seq):
    """resolved iff: compiles clean, no sorry, and a resolution declaration exists."""
    src = open(fp, encoding='utf-8').read()
    has_errors = bool(re.search(r'\.lean:\d+:\d+:\s*error', out))
    has_sorry = bool(re.search(r'\bsorry\b', src))
    proof = re.search(rf'\btheorem pos{seq}_proof\b', src)
    refut = re.search(rf'\btheorem pos{seq}_refutation\b', src)
    if has_errors or has_sorry or out.strip() == 'TIMEOUT':
        return 'unresolved', {'has_errors': has_errors, 'has_sorry': has_sorry,
                              'proof_decl': bool(proof), 'refutation_decl': bool(refut)}
    if proof:
        return 'resolved_proof', {'has_errors': False, 'has_sorry': False, 'proof_decl': True}
    if refut:
        return 'resolved_refutation', {'has_errors': False, 'has_sorry': False, 'refutation_decl': True}
    return 'unresolved', {'has_errors': False, 'has_sorry': False,
                          'note': 'clean compile but no resolution declaration'}


def end(seq, force_compile=True):
    st = current_state(seq)
    if not st or st.get('end') is not None:
        print(f'ERROR: no open window for position {seq}')
        sys.exit(1)
    started = st['start']['epoch']
    elapsed = time.time() - started
    fp, snapdir = pos_paths(seq)
    if not os.path.exists(fp):
        print(f'ERROR: attempt file missing: {fp}')
        sys.exit(1)
    out, compile_s, timed_out = compile_attempt(fp)
    outcome, detail = decide_outcome(fp, out, seq)
    resolved = outcome.startswith('resolved')
    if not resolved and elapsed < WINDOW_S:
        remaining = WINDOW_S - elapsed
        print(f'REFUSED: unresolved attempt may not close before {WINDOW_S}s. '
              f'elapsed {elapsed:.0f}s, remaining {remaining:.0f}s (~{remaining/60:.1f} min)')
        print('the window stays open — keep working')
        sys.exit(2)
    snaps = []
    if os.path.isdir(snapdir):
        snaps = sorted(os.listdir(snapdir))
    filebytes = open(fp, 'rb').read()
    rec = {'seq': seq, 'event': 'end',
           'ts': datetime.datetime.now(datetime.timezone.utc).isoformat(),
           'epoch': time.time(),
           'start_epoch': started,
           'elapsed_s': round(time.time() - started, 1),
           'outcome': outcome, 'resolved': resolved,
           'compile_digest': sha(out.encode('utf-8', errors='replace')).hexdigest()[:16],
           'compile_s': round(compile_s, 1), 'compile_timed_out': timed_out,
           'file_sha256': sha(filebytes).hexdigest(),
           'n_snapshots': len(snaps),
           'cursory': (not resolved) and len(snaps) < 3,
           'detail': detail}
    append_log(rec)
    print(f'WINDOW CLOSED pos{seq}: {outcome} | elapsed {rec["elapsed_s"]:.0f}s '
          f'({rec["elapsed_s"]/60:.1f} min) | snapshots {len(snaps)} | cursory {rec["cursory"]}')
    if not resolved:
        print(f'compile detail: {json.dumps(detail)[:200]}')


def snapshot(seq):
    fp, snapdir = pos_paths(seq)
    if not os.path.exists(fp):
        return False
    os.makedirs(snapdir, exist_ok=True)
    data = open(fp, 'rb').read()
    h = sha(data).hexdigest()[:12]
    existing = {f for f in os.listdir(snapdir)} if os.path.isdir(snapdir) else set()
    name = f'{h}.lean'
    if name not in existing:
        open(os.path.join(snapdir, name), 'wb').write(data)
        return True
    return False


def status(seq):
    st = current_state(seq)
    if not st:
        print(f'pos{seq}: no window')
        return
    if st.get('end'):
        print(f'pos{seq}: CLOSED {st["end"]["outcome"]} elapsed {st["end"]["elapsed_s"]}s')
        return
    elapsed = time.time() - st['start']['epoch']
    print(f'pos{seq}: OPEN {elapsed:.0f}s elapsed, {max(0, WINDOW_S - elapsed):.0f}s to earliest close')


if __name__ == '__main__':
    if len(sys.argv) < 3:
        print('usage: harness.py start|end|snapshot|status <seq>')
        sys.exit(1)
    cmd, seq = sys.argv[1], int(sys.argv[2])
    {'start': start, 'end': end, 'snapshot': lambda s: print('snapshot taken' if snapshot(s) else 'no change'),
     'status': status}[cmd](seq)
