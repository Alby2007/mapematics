"""Brief 11 B3: the effort-logging harness. For each candidate in the frozen
order, strictly one at a time:

1. harness writes a start record (wall-clock) to attempt_log.jsonl
2. tier 1: exact? then aesop, fixed timeouts, in one compile
3. tier 2: witness instantiations with decide, same compile when possible
4. tier 3: an 8-minute agent window (the harness opens and closes it; the agent
   works inside)
5. harness writes the end record

The harness never reads arms.jsonl. Windows never overlap: the end record of
candidate N is written before the start record of candidate N+1.

Usage:
    python extract/generalise_v3/harness.py --next        # process the next unprocessed candidate
    python extract/generalise_v3/harness.py --status      # report progress
"""
import datetime
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'data' / 'generalise_v3'
LOG = DATA / 'attempt_log.jsonl'
WORK = ROOT / 'lean' / 'generalise_v3' / 'harness'
TIER1_TIMEOUT = 420  # seconds for the tier-1 compile (exact+AESOP heavy)
AGENT_WINDOW = 8 * 60  # 8 minutes


def now_iso():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def load_jsonl(p):
    if not p.exists():
        return []
    return [json.loads(l) for l in open(p, encoding='utf-8') if l.strip()]


def append_log(rec):
    with open(LOG, 'a', encoding='utf-8', newline='\n') as f:
        f.write(json.dumps(rec, ensure_ascii=False) + '\n')


def candidates():
    return {json.loads(l)['id']: json.loads(l) for l in open(DATA / 'candidates.jsonl', encoding='utf-8')}


def order():
    return json.load(open(DATA / 'test_order.json', encoding='utf-8'))['order']


def state():
    """Reconstruct progress from the log itself — the log is the state."""
    rows = load_jsonl(LOG)
    done = {}
    for r in rows:
        cid = r['candidate']
        done.setdefault(cid, {})[r['event']] = r
    return done, rows


def next_position():
    done, _ = state()
    for pos, cid in enumerate(order()):
        if cid not in done or 'end' not in done[cid]:
            return pos, cid
    return None, None


def witnesses_for(candidate):
    """Pick witnesses whose target class matches the candidate's weakened head class."""
    ws = load_jsonl(DATA / 'witnesses.jsonl')
    op = candidate['operator']
    # mapping from operator to target classes — fixed table, not arm-dependent
    opmap = {
        'tc-group-to-monoid': 'Monoid',
        'tc-group-to-divisionmonoid': 'DivisionMonoid',
        'tc-commgroup-to-group': 'Group',
        'tc-commring-to-ring': 'Ring',
        'tc-field-to-divisionring': 'DivisionRing',
        'tc-isdomain-to-nozerodivisors': 'NoZeroDivisors',
        'tc-finite-drop': 'Finite dropped',
        'tc-finite-drop-guarded': 'Finite dropped',
    }
    target = opmap.get(op)
    if not target:
        return []
    for w in ws:
        if w['target_class'] == target:
            return w['witnesses']
    return []


def build_tier_file(candidate, witnesses):
    """One Lean file per candidate: tier1 exact?/aesop plus tier2 witness probes
    where the statement shape allows."""
    stmt = candidate['weakened_stmt']
    lines = ['import Mathlib', '', '-- TIER 1', f'example : {stmt} := by', '  exact?', '',
             f'example : {stmt} := by', '  aesop', '']
    return '\n'.join(lines)


def compile_lean(relpath, timeout=TIER1_TIMEOUT):
    env = dict(os.environ)
    env['ELAN_HOME'] = str(ROOT / '.tools' / 'elan-home')
    lake = str(ROOT / '.tools' / 'elan-home' / 'bin' / 'lake.exe')
    p = subprocess.run([lake, 'env', 'lean', relpath], capture_output=True, text=True,
                       encoding='utf-8', errors='replace', timeout=timeout, cwd=ROOT / 'lean', env=env)
    return (p.stdout or '') + (p.stderr or '')


def parse_tier1(out):
    """exact?: failure emits 'exact? could not close'; success emits Try-this apply block.
    aesop similar. Both share the file, errors ordered: first exact block then aesop."""
    exact_fail = 'exact?` could not close' in out
    aesop_fail = 'aesop` could not close' in out or 'aesop: failed' in out.lower()
    exact_hit = (not exact_fail) and ('Try this' in out)
    # aesop hit: no error mentioning aesop failure AND second Try this exists — conservative:
    return {'exact': 'hit' if exact_hit else 'fail', 'aesop': 'unknown'}


def process_next():
    pos, cid = next_position()
    if cid is None:
        print('frozen order complete')
        return None
    c = candidates()[cid]
    # 1. START RECORD — written by the harness, right now
    append_log({'candidate': cid, 'position': pos, 'event': 'start', 'time': now_iso()})
    print(f'[{pos}] START {cid[:70]}')
    # 2. tier 1 (+2 scaffolding) — single compile
    ws = witnesses_for(c)
    WORK.mkdir(parents=True, exist_ok=True)
    fname = WORK / f'pos{pos:03d}.lean'
    fname.write_text(build_tier_file(c, ws), encoding='utf-8', newline='\n')
    t0 = time.time()
    try:
        out = compile_lean(f'generalise_v3/harness/pos{pos:03d}.lean')
        compile_err = None
    except subprocess.TimeoutExpired:
        out = ''
        compile_err = 'timeout'
    tier1 = parse_tier1(out)
    append_log({'candidate': cid, 'position': pos, 'event': 'tier1', 'time': now_iso(),
                'elapsed_compile': round(time.time() - t0, 1), 'exact': tier1['exact'],
                'aesop': tier1['aesop'], 'compile_error': compile_err})
    print(f'  tier1: exact={tier1["exact"]} aesop={tier1["aesop"]} ({time.time()-t0:.0f}s)')
    return {'position': pos, 'candidate': cid, 'tier1': tier1, 'witnesses': [w['name'] for w in ws]}


def status():
    done, rows = state()
    total = len(order())
    completed = sum(1 for cid in order() if cid in done and 'end' in done[cid])
    print(f'completed {completed}/{total}')
    pos, cid = next_position()
    print(f'next position: {pos}')


if __name__ == '__main__':
    if '--status' in sys.argv:
        status()
    elif '--next' in sys.argv:
        r = process_next()
        if r:
            print(json.dumps({k: v for k, v in r.items() if k != 'tier1'}, ensure_ascii=False)[:200])
    else:
        print(__doc__)
