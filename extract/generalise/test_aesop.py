"""B3 step 2: aesop automation on candidates with no exact? hit."""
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
OUTDIR = LEAN / 'generalise' / 'aesop'
RESULTS = ROOT / 'data' / 'generalise' / 'aesop_results.jsonl'


def run_one(item):
    cid = item['id']
    safe = re.sub(r'[^A-Za-z0-9_.-]', '_', cid)[:120]
    fp = OUTDIR / f'ae_{safe}.lean'
    fp.write_text(f'import Mathlib\n\n-- @@{cid}\nexample : {item["weakened_stmt"]} := by aesop?\n', encoding='utf-8')
    env = dict(os.environ)
    env['ELAN_HOME'] = os.path.abspath(ROOT / '.tools' / 'elan-home')
    try:
        p = subprocess.run(
            [os.path.abspath(LAKE), 'env', 'lean', str(fp)],
            capture_output=True, text=True, encoding='utf-8', errors='replace',
            timeout=560, env=env, cwd=str(LEAN))
        out = (p.stdout or '') + (p.stderr or '')
    except subprocess.TimeoutExpired:
        return {'id': cid, 'aesop_status': 'timeout', 'raw': ''}
    m = re.search(r'Try this:?\s*\n?\s*(?:\[apply\]\s*)?\n?\s*((?:exact|apply|refine)\s+[^\n]+)', out)
    sugg = m.group(1).strip() if m else None
    if sugg and 'sorry' not in sugg:
        status = 'closed'
    elif 'error' in out and 'unsolved goals' not in out.lower():
        status = 'failed'
    elif 'aesop: failed' in out or 'unsolved goals' in out.lower() or 'error' in out:
        status = 'failed'
    else:
        status = 'incomplete'
    return {'id': cid, 'aesop_status': status, 'suggestion': sugg, 'raw': out[-1200:]}


def main():
    OUTDIR.mkdir(parents=True, exist_ok=True)
    todo = [json.loads(l) for l in open(ROOT / 'data/generalise/aesop_todo.jsonl', encoding='utf-8')]
    done = set()
    if RESULTS.exists():
        for l in open(RESULTS, encoding='utf-8'):
            done.add(json.loads(l)['id'])
    todo = [t for t in todo if t['id'] not in done]
    print(f'{len(todo)} to aesop ({len(done)} done)', flush=True)
    with open(RESULTS, 'a', encoding='utf-8', newline='\n') as out:
        with ThreadPoolExecutor(max_workers=4) as pool:
            futures = {pool.submit(run_one, t): t for t in todo}
            n = 0
            for fut in as_completed(futures):
                r = fut.result()
                out.write(json.dumps(r, ensure_ascii=False) + '\n')
                out.flush()
                n += 1
                if n % 10 == 0 or n == len(todo):
                    print(f'{n}/{len(todo)} done', flush=True)
    print('aesop run complete')


if __name__ == '__main__':
    main()
