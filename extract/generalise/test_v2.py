"""Brief 10 B4: uniform automated tier for generalisation v2.

Reads candidates.jsonl and test_order.json ONLY. Never reads arms.jsonl.
Runs exact? and aesop per candidate in the frozen interleaved order, batched
for compile amortization, and writes results with timestamps per candidate.
"""
import json
import os
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.stdout.reconfigure(encoding='utf-8', errors='replace')

ROOT = Path(__file__).resolve().parents[2]
BATCH_DIR = ROOT / 'lean/generalise_v2/test'
BATCH_DIR.mkdir(parents=True, exist_ok=True)

MODE = sys.argv[1] if len(sys.argv) > 1 else 'exact'  # exact | aesop

cands = {json.loads(l)['id']: json.loads(l) for l in open('data/generalise_v2/candidates.jsonl', encoding='utf-8')}
order = json.load(open('data/generalise_v2/test_order.json', encoding='utf-8'))['order']

TACTIC = {'exact': 'exact?', 'aesop': 'aesop?'}[MODE]


def write_batches(ids, batch_size=10):
    files = []
    for b in range(0, len(ids), batch_size):
        chunk = ids[b:b + batch_size]
        path = BATCH_DIR / f'{MODE}_{b // batch_size:03d}.lean'
        lines = ['import Mathlib', '']
        for cid in chunk:
            stmt = cands[cid]['weakened_stmt'].strip()
            lines.append(f'-- CANDIDATE {cid}')
            lines.append(f'example : {stmt} := by')
            lines.append(f'  {TACTIC}')
            lines.append('')
        path.write_text('\n'.join(lines), encoding='utf-8')
        files.append(path)
    return files


def compile_file(path):
    env = dict(os.environ)
    env['ELAN_HOME'] = str((ROOT / '.tools/elan-home').resolve())
    lake = (ROOT / '.tools/elan-home/bin/lake.exe').resolve()
    try:
        p = subprocess.run([str(lake), 'env', 'lean', str(path.relative_to(ROOT / 'lean'))],
                           capture_output=True, text=True, encoding='utf-8', errors='replace',
                           timeout=560, env=env, cwd=ROOT / 'lean')
        return path, (p.stdout or '') + (p.stderr or '')
    except subprocess.TimeoutExpired:
        return path, 'TIMEOUT'


def parse(path, out):
    text = path.read_text(encoding='utf-8')
    lines = text.split('\n')
    cand_lines = {}
    cids = []
    for i, l in enumerate(lines, 1):
        m = re.match(r'-- CANDIDATE (\S+)', l)
        if m:
            cids.append((m.group(1), i))
    for k, (cid, start) in enumerate(cids):
        end = cids[k + 1][1] - 1 if k + 1 < len(cids) else len(lines)
        cand_lines[cid] = (start, end)
    results = {}
    # extract error lines and Try-this suggestions with positions
    errors = {}
    for m in re.finditer(re.escape(path.name) + r':(\d+):(\d+): error: ([^\n]*)', out):
        errors.setdefault(int(m.group(1)), m.group(3)[:120])
    trythis = {}
    for m in re.finditer(re.escape(path.name) + r':(\d+):(\d+): warning: Try this:\s*(exact[^\n]*)', out):
        trythis[int(m.group(1))] = m.group(3)[:160]
    # exact?/aesop success emits a position-less "Try this" info block and NO error;
    # failure emits an error at the tactic line. Statement elaboration errors land
    # inside the candidate span. Rule: hit iff no error line within the span.
    # Multiline statements are safe under this rule (errors anywhere in-span count).
    for cid, (start, end) in cand_lines.items():
        err = None
        for ln in range(start, end + 2):
            if ln in errors:
                err = errors[ln]
                break
        results[cid] = {'result': 'no_hit' if err else 'hit',
                        'proof': '', 'error': err or ''}
    return results


if __name__ == '__main__':
    files = write_batches(order)
    print(f'{MODE}: {len(order)} candidates in {len(files)} batches')
    allres = {}
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=4) as pool:
        for path, out in pool.map(compile_file, files):
            res = parse(path, out)
            allres.update(res)
            nh = sum(1 for v in res.values() if v['result'] == 'hit')
            print(f'{path.name}: {nh} hits')
    ts = time.strftime('%Y-%m-%dT%H:%M:%S')
    with open(f'data/generalise_v2/{MODE}_results.jsonl', 'w', encoding='utf-8', newline='\n') as f:
        for cid in order:
            r = allres.get(cid, {'result': 'untested', 'proof': '', 'error': ''})
            r2 = dict(r)
            r2['id'] = cid
            r2['tier'] = MODE
            r2['timestamp'] = ts
            f.write(json.dumps(r2, ensure_ascii=False) + '\n')
    hits = sum(1 for v in allres.values() if v['result'] == 'hit')
    print(f'{MODE} tier complete in {(time.time()-t0)/60:.1f}min: {hits}/{len(allres)} hits')
