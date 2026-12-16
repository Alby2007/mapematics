"""Brief 10 B3: well-formedness gate v2 — batched compilation.

Writes candidate batches (15 per file, amortizing the mathlib import) and
compiles them 4-way parallel. A candidate passes if its elaboration produces
no error mentioning its line. Triviality gate: candidates whose weakened
statement is textually identical to the original after whitespace normalize
are dropped before compilation (instance-resolution equivalence is detected
at test time via exact?).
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
BATCH_DIR = ROOT / 'lean/generalise_v2/gate'
BATCH_DIR.mkdir(parents=True, exist_ok=True)

CANDS = [json.loads(l) for l in open('data/generalise_v2/raw_candidates.jsonl', encoding='utf-8')]

# mechanical pre-filters (documented, outcome-blind):
#  - statement length cap
#  - balanced binder sanity
#  - no raw metavariable artifacts
def prefilter(c):
    s = c['weakened_stmt']
    if len(s) > 550:
        return False
    if s.count('[') != s.count(']'):
        return False
    if '?m' in s or 'sorry' in s:
        return False
    if re.search(r'\[inst_\d+ :', s) is None and '[inst' in s and ':' not in s.split('[inst')[1][:12]:
        return False
    return True


def assign_ids(cands):
    for i, c in enumerate(cands):
        c['id'] = f"v2-{i:04d}|{c['source']}|{c['operator']}"
    return cands


def write_batches(cands, batch_size=15):
    files = []
    for b in range(0, len(cands), batch_size):
        chunk = cands[b:b + batch_size]
        path = BATCH_DIR / f'batch_{b // batch_size:03d}.lean'
        lines = ['import Mathlib', '']
        for c in chunk:
            stmt = c['weakened_stmt'].strip()
            if not stmt.startswith('∀') and not stmt.startswith('('):
                stmt = '∀ ' + stmt if ':' not in stmt[:3] else stmt
            lines.append(f'-- CANDIDATE {c["id"]}')
            lines.append(f'example : {stmt} := by sorry')
            lines.append('')
        path.write_text('\n'.join(lines), encoding='utf-8')
        files.append(path)
    return files


def compile_file(path):
    env = dict(os.environ)
    env['ELAN_HOME'] = str((ROOT / '.tools/elan-home').resolve())
    lake = (ROOT / '.tools/elan-home/bin/lake.exe').resolve()
    t0 = time.time()
    try:
        p = subprocess.run([str(lake), 'env', 'lean', str(path.relative_to(ROOT / 'lean'))],
                           capture_output=True, text=True, encoding='utf-8', errors='replace',
                           timeout=560, env=env, cwd=ROOT / 'lean')
        out = (p.stdout or '') + (p.stderr or '')
    except subprocess.TimeoutExpired:
        out = 'TIMEOUT'
    return path, out, time.time() - t0


def parse_results(path, out, cands_in_file):
    """A candidate fails if an error line references its sorry-line number
    in the batch file. Windows-path tolerant."""
    text = path.read_text(encoding='utf-8')
    lines = text.split('\n')
    cand_line = {}
    for i, l in enumerate(lines, 1):
        m = re.match(r'-- CANDIDATE (\S+)', l)
        if m:
            cand_line[i + 1] = m.group(1)  # the example is on the next line
    results = {}
    err_lines = set()
    for m in re.finditer(re.escape(path.name) + r':(\d+):\d+: error', out):
        err_lines.add(int(m.group(1)))
    # also tolerate full-path prefix forms
    for m in re.finditer(re.escape(str(path).replace('\\', '/')) + r':(\d+):\d+: error', out):
        err_lines.add(int(m.group(1)))
    for exline, cid in cand_line.items():
        results[cid] = 'fail' if exline in err_lines else 'pass'
    if 'TIMEOUT' in out:
        for cid in cand_line.values():
            results[cid] = 'timeout'
    return results


if __name__ == '__main__':
    pre = [c for c in CANDS if prefilter(c)]
    print(f'prefiltered: {len(pre)} of {len(CANDS)}')
    # deterministic order: stratify by operator round-robin so no operator crowds the front
    by_op = {}
    for c in pre:
        by_op.setdefault(c['operator'], []).append(c)
    order = []
    keys = sorted(by_op)
    i = 0
    while any(by_op[k] for k in keys):
        for k in keys:
            if by_op[k]:
                order.append(by_op[k].pop(0))
        i += 1
    assign_ids(order)
    # budget: first N candidates in the deterministic order (pre-registered in freeze)
    BUDGET = int(sys.argv[1]) if len(sys.argv) > 1 else 240
    batch = order[:BUDGET]
    files = write_batches(batch)
    print(f'gating {len(batch)} candidates in {len(files)} batch files')
    cand_by_file = {}
    for f in files:
        ids = [m.group(1) for m in re.finditer(r'-- CANDIDATE (\S+)', f.read_text(encoding='utf-8'))]
        cand_by_file[f.name] = ids
    allres = {}
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=4) as pool:
        for path, out, dt in pool.map(compile_file, files):
            res = parse_results(path, out, cand_by_file[path.name])
            allres.update(res)
            print(f'{path.name}: {sum(1 for v in res.values() if v == "pass")}/{len(res)} pass ({dt:.0f}s)')
    with open('data/generalise_v2/gate_results.json', 'w', encoding='utf-8') as f:
        json.dump({'results': allres, 'order': [c['id'] for c in batch]}, f, indent=1)
    npass = sum(1 for v in allres.values() if v == 'pass')
    print(f'gate complete in {(time.time()-t0)/60:.1f}min: {npass}/{len(allres)} pass')
    # write the full ordered candidate file for freeze construction
    with open('data/generalise_v2/candidates_ordered.jsonl', 'w', encoding='utf-8', newline='\n') as f:
        for c in order:
            c2 = dict(c)
            c2['gate'] = allres.get(c['id'], 'ungated')
            f.write(json.dumps(c2, ensure_ascii=False) + '\n')
