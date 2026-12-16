"""B3 step 1: exact? retrodiction on every frozen candidate.

One Lean file per candidate: `example : <weakened> := by exact?` — parse the
suggestion. Incremental checkpointing after every candidate (the Brief 8
lesson). Parallel workers.
"""
import json
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / 'lean'
LAKE = ROOT / '.tools' / 'elan-home' / 'bin' / 'lake.exe'
OUTDIR = LEAN / 'generalise' / 'exact'
RESULTS = ROOT / 'data' / 'generalise' / 'exact_results.jsonl'


def run_one(cand):
    cid = cand['id']
    safe = re.sub(r'[^A-Za-z0-9_.-]', '_', cid)[:120]
    fp = OUTDIR / f'ex_{safe}.lean'
    stmt = cand['weakened_stmt']
    fp.write_text(f'import Mathlib\n\n-- @@{cid}\nexample : {stmt} := by exact?\n', encoding='utf-8')
    env = dict(os.environ)
    env['ELAN_HOME'] = os.path.abspath(ROOT / '.tools' / 'elan-home')
    try:
        p = subprocess.run(
            [os.path.abspath(LAKE), 'env', 'lean', str(fp)],
            capture_output=True, text=True, encoding='utf-8', errors='replace',
            timeout=560, env=env, cwd=str(LEAN))
        out = (p.stdout or '') + (p.stderr or '')
    except subprocess.TimeoutExpired:
        return {'id': cid, 'exact_status': 'timeout', 'raw': ''}
    # parse exact? output — suggestions come as "Try this: exact ..."
    sugg = None
    m = re.search(r'Try this:?\s*\n?\s*(exact[^\n]*)', out)
    if m:
        sugg = m.group(1).strip()
    has_error = 'error' in out
    if sugg:
        status = 'hit'
    elif has_error:
        status = 'no_hit'
    else:
        status = 'incomplete'
    return {'id': cid, 'exact_status': status, 'suggestion': sugg,
            'raw': out[-1500:] if out else ''}


def main():
    OUTDIR.mkdir(parents=True, exist_ok=True)
    cands = [json.loads(l) for l in open(ROOT / 'data/generalise/candidates.jsonl', encoding='utf-8')]
    done = set()
    if RESULTS.exists():
        for l in open(RESULTS, encoding='utf-8'):
            done.add(json.loads(l)['id'])
    todo = [c for c in cands if c['id'] not in done]
    print(f'{len(todo)} candidates to exact? ({len(done)} already done)', flush=True)

    with open(RESULTS, 'a', encoding='utf-8', newline='\n') as out:
        with ThreadPoolExecutor(max_workers=4) as pool:
            futures = {pool.submit(run_one, c): c for c in todo}
            n = 0
            for fut in as_completed(futures):
                r = fut.result()
                out.write(json.dumps(r, ensure_ascii=False) + '\n')
                out.flush()
                n += 1
                if n % 10 == 0 or n == len(todo):
                    print(f'{n}/{len(todo)} complete', flush=True)
    print('exact? run complete')


if __name__ == '__main__':
    main()
