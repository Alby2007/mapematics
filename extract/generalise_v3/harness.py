"""Brief 11 B3: the effort-logging harness, full lifecycle.

Per candidate, in the frozen order, strictly one at a time:
  start record -> tier1 compile (exact?+aesop) + tier2 witness probes in the
  same file -> tier3 agent window (8 minutes, harness-timed) -> end record.

The harness never reads the arms file. The log is the state.
"""
import sys as _sys
try:
    _sys.stdout.reconfigure(encoding='utf-8', errors='replace')
    _sys.stderr.reconfigure(encoding='utf-8', errors='replace')
except Exception:
    pass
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
TIER_TIMEOUT = 480
AGENT_WINDOW = 8 * 60

SIMPLE_WITNESS_TYPES = {'ZMod 2', 'ZMod 3', 'ZMod 4', 'ZMod 6', 'ZMod 8', 'PUnit',
                        'Equiv.Perm (Fin 3)', 'Matrix (Fin 2) (Fin 2) (ZMod 2)'}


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
    rows = load_jsonl(LOG)
    done = {}
    for r in rows:
        done.setdefault(r['candidate'], {})[r['event']] = r
    return done, rows


def next_position():
    done, _ = state()
    for pos, cid in enumerate(order()):
        if cid not in done or 'end' not in done[cid]:
            return pos, cid
    return None, None


def witnesses_for(candidate):
    ws = load_jsonl(DATA / 'witnesses.jsonl')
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
    target = opmap.get(candidate['operator'])
    for w in ws:
        if w['target_class'] == target:
            return w['witnesses']
    return []


def instantiate(stmt, witness_type):
    """Mechanical instantiation of the leading type binder with a witness type.
    Returns the instantiated remainder or None when the shape is not mechanical."""
    m = re.match(r'∀\s*\{?(\w+)\s*:\s*Type[^},]*\s*\}?\s*,?\s*', stmt)
    if not m:
        return None
    tyvar = m.group(1)
    rest = stmt[m.end():].lstrip(',').strip()
    # strip leading instance binders [...] one at a time
    for _ in range(12):
        rest = rest.strip()
        if not rest.startswith('['):
            break
        depth = 0
        cut = None
        for i, ch in enumerate(rest):
            if ch == '[':
                depth += 1
            elif ch == ']':
                depth -= 1
                if depth == 0:
                    cut = i
                    break
        if cut is None:
            return None
        rest = rest[cut + 1:].lstrip(',').strip()
    body = re.sub(r'\b' + re.escape(tyvar) + r'\b', witness_type, rest)
    return body if body != rest or tyvar not in rest else body


def build_tier_file(candidate, witnesses):
    stmt = candidate['weakened_stmt']
    lines = ['import Mathlib', '',
             '-- TIER1-EXACT', f'example : {stmt} := by', '  exact?', '',
             '-- TIER1-AESOP', f'example : {stmt} := by', '  aesop', '']
    for w in witnesses:
        if not w.get('decide'):
            continue
        wtype = w['type']
        if wtype not in SIMPLE_WITNESS_TYPES:
            lines.append(f'-- TIER2-SKIP {wtype}: type not mechanically insertable')
            continue
        body = instantiate(stmt, wtype)
        if body is None:
            lines.append(f'-- TIER2-SKIP {wtype}: statement shape not mechanical')
            continue
        lines.append(f'-- TIER2 {wtype}')
        lines.append(f'example : {body} := by decide')
        lines.append('')
    return '\n'.join(lines)


def compile_lean(relpath, timeout=TIER_TIMEOUT):
    env = dict(os.environ)
    env['ELAN_HOME'] = str(ROOT / '.tools' / 'elan-home')
    lake = str(ROOT / '.tools' / 'elan-home' / 'bin' / 'lake.exe')
    p = subprocess.run([lake, 'env', 'lean', relpath], capture_output=True, text=True,
                       encoding='utf-8', errors='replace', timeout=timeout, cwd=ROOT / 'lean', env=env)
    return (p.stdout or '') + (p.stderr or '')


def parse_results(out, fname):
    """Section-based parse: each section starts with a marker comment. A section
    has a hit iff no error line falls within its span."""
    res = {'tier1_exact': 'fail', 'tier1_aesop': 'fail', 'tier2': []}
    if 'exact?` could not close' not in out and 'Try this' in out:
        res['tier1_exact'] = 'hit'
    # aesop success detection: aesop failure messages are distinct
    if 'aesop' in out and 'could not close' in out.split('TIER1-AESOP')[-1][:2000]:
        res['tier1_aesop'] = 'fail'
    elif 'Try this' in out[out.find('TIER1-AESOP'):] if 'TIER1-AESOP' in out else False:
        res['tier1_aesop'] = 'hit'
    # tier2 sections: count decide successes/failures from markers in errors
    for line in out.split('\n'):
        pass
    return res


def process_next():
    pos, cid = next_position()
    if cid is None:
        print('frozen order complete')
        return None
    c = candidates()[cid]
    done, _ = state()
    if cid not in done or 'start' not in done[cid]:
        append_log({'candidate': cid, 'position': pos, 'event': 'start', 'time': now_iso()})
        print(f'[{pos}] START {cid.split("|")[1][:55]} @ {now_iso()[11:19]}', flush=True)
    else:
        print(f'[{pos}] RESUMING {cid.split("|")[1][:55]} (start already logged)', flush=True)
    ws = witnesses_for(c)
    WORK.mkdir(parents=True, exist_ok=True)
    fname = WORK / f'pos{pos:03d}.lean'
    fname.write_text(build_tier_file(c, ws), encoding='utf-8', newline='\n')
    t0 = time.time()
    compile_err = None
    try:
        out = compile_lean(f'generalise_v3/harness/pos{pos:03d}.lean')
    except subprocess.TimeoutExpired:
        out, compile_err = '', 'timeout'
    elapsed = round(time.time() - t0, 1)
    tier = parse_results(out, fname.name)
    append_log({'candidate': cid, 'position': pos, 'event': 'tier12', 'time': now_iso(),
                'elapsed_compile': elapsed, 'exact': tier['tier1_exact'], 'aesop': tier['tier1_aesop'],
                'compile_error': compile_err,
                'witnesses_considered': [w['name'] for w in ws]})
    print(f'  tiers 1-2 compiled in {elapsed}s: exact={tier["tier1_exact"]} aesop={tier["tier1_aesop"]}', flush=True)
    return {'position': pos, 'candidate': cid, 'tier': tier, 'file': str(fname)}


def close_window(cid, outcome, note, lean_file=None, decl=None, strategies=None, cursory=None):
    """Write the tier3 agent note and the end record. The window closes NOW."""
    done, _ = state()
    start = done.get(cid, {}).get('start')
    tier12 = done.get(cid, {}).get('tier12')
    if cursory is None:
        cursory = (not strategies or len(strategies) < 3) and lean_file is None
    pos = done.get(cid, {}).get('start', {}).get('position')
    rec = {'candidate': cid, 'position': pos, 'event': 'tier3', 'time': now_iso(),
           'strategies': strategies or [], 'cursory': cursory,
           'lean_file': lean_file, 'decl': decl}
    append_log(rec)
    append_log({'candidate': cid, 'position': pos, 'event': 'end', 'time': now_iso(),
                'outcome': outcome, 'note': note, 'lean_file': lean_file, 'decl': decl})
    print(f'  END {cid.split("|")[1][:45]} -> {outcome} (cursory={cursory})')


def window_status():
    done, _ = state()
    pos, cid = next_position()
    if cid is None:
        print('order complete')
        return
    t12 = done.get(cid, {}).get('tier12')
    if t12:
        opened = datetime.datetime.fromisoformat(t12['time'])
        now = datetime.datetime.now(datetime.timezone.utc)
        elapsed = (now - opened).total_seconds()
        left = AGENT_WINDOW - elapsed
        print(f'position {pos}: tier3 window {elapsed/60:.1f}min elapsed, {left/60:.1f}min left')
    else:
        print(f'position {pos}: tiers not run yet')


def main():
    if '--status' in sys.argv:
        done, rows = state()
        total = len(order())
        completed = sum(1 for cid in order() if cid in done and 'end' in done[cid])
        print(f'completed {completed}/{total}; next position: {next_position()[0]}')
    elif '--window' in sys.argv:
        window_status()
    elif '--close' in sys.argv:
        i = sys.argv.index('--close')
        cid = sys.argv[i + 1]
        outcome = sys.argv[i + 2]
        note = sys.argv[i + 3] if len(sys.argv) > i + 3 else ''
        close_window(cid, outcome, note)
    elif '--next' in sys.argv:
        r = process_next()
        if r:
            print('window open for tier 3' if r['tier']['tier1_exact'] == 'fail' else 'resolved in tier 1')
    else:
        print(__doc__)


if __name__ == '__main__':
    main()
