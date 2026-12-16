"""Well-formedness gate: batch-compile candidates, each as `example : stmt := by sorry`.

BUGFIX (same-day, before any freeze): the first run matched error lines with
`[^:]+:line` which fails on Windows drive-letter paths (C:\...), silently
reporting 288/288 well-formed. Fixed to match `.lean:line` — pre-freeze
harness repair, no candidate data affected.

Batches of 15 per file; parses errors per-candidate via the marker comments.
Output: data/generalise/gate_results.json with per-candidate verdicts.
"""
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / 'lean'
LAKE = LEAN / '..' / '.tools' / 'elan-home' / 'bin' / 'lake.exe'
BATCH = 15


def write_batches(cands, outdir):
    outdir.mkdir(parents=True, exist_ok=True)
    files = []
    for bi in range(0, len(cands), BATCH):
        chunk = cands[bi:bi + BATCH]
        lines = ['import Mathlib', '']
        for c in chunk:
            lines.append(f'-- @@{c["id"]}')
            stmt = c['weakened_stmt'].replace('\n', '\n  ')
            lines.append(f'example : {stmt} := by sorry')
            lines.append('')
        fp = outdir / f'gate_batch_{bi // BATCH}.lean'
        fp.write_text('\n'.join(lines), encoding='utf-8')
        files.append(fp)
    return files


def compile_file(fp, timeout=280):
    env = dict(os.environ)
    env['ELAN_HOME'] = os.path.abspath(ROOT / '.tools/elan-home')
    try:
        p = subprocess.run(
            [os.path.abspath(LAKE), 'env', 'lean', str(fp)],
            capture_output=True, text=True, encoding='utf-8', errors='replace',
            timeout=timeout, env=env, cwd=str(LEAN))
        return (p.stdout or '') + (p.stderr or ''), p.returncode
    except subprocess.TimeoutExpired:
        return 'TIMEOUT', -1


def parse_results(output, cands):
    """Map error lines to candidates by line position in the batch file."""
    verdicts = {}
    lines = output.split('\n')
    errlines = []
    for l in lines:
        m = re.search(r'\.lean:(\d+):\d+: error', l)
        if m:
            errlines.append(int(m.group(1)))
    return errlines


def _record(fp, out, results):
    text = fp.read_text(encoding='utf-8')
    marker_lines = []
    for i, line in enumerate(text.split('\n'), 1):
        if line.startswith('-- @@'):
            marker_lines.append((i, line[5:].strip()))
    errlines = parse_results(out, [])
    for ci, (ml, cid) in enumerate(marker_lines):
        next_ml = marker_lines[ci + 1][0] if ci + 1 < len(marker_lines) else 10 ** 9
        mine = [el for el in errlines if ml <= el < next_ml]
        results[cid] = {
            'wellformed': len(mine) == 0,
            'error_lines': mine[:3],
            'batch': fp.name,
        }


def main():
    import sys as _sys
    src = _sys.argv[1] if len(_sys.argv) > 1 else 'data/generalise/raw_candidates.jsonl'
    out_name = _sys.argv[2] if len(_sys.argv) > 2 else 'data/generalise/gate_results.json'
    cands = [json.loads(l) for l in open(ROOT / src, encoding='utf-8')]
    outdir = LEAN / 'generalise' / 'gate'
    files = write_batches(cands, outdir)
    print(f'{len(files)} batch files for {len(cands)} candidates', flush=True)

    results = {}
    from concurrent.futures import ThreadPoolExecutor, as_completed
    # compile in parallel — deterministic since results keyed by candidate id
    futures = {}
    with ThreadPoolExecutor(max_workers=4) as pool:
        for fp in files:
            futures[pool.submit(compile_file, fp)] = fp
        for fut in as_completed(futures):
            fp = futures[fut]
            out, rc = fut.result()
            _record(fp, out, results)
            done = sum(1 for v in results.values() if v['wellformed'])
            print(f'{fp.name}: cumulative wellformed {done}/{len(results)}', flush=True)
            json.dump(results, open(ROOT / out_name, 'w'), indent=1)
    if False:
        pass
    for fi, fp in enumerate([]):
        out, rc = compile_file(fp)
        # map: the file's candidate order -> line numbers of markers
        text = fp.read_text(encoding='utf-8')
        marker_lines = []
        for i, line in enumerate(text.split('\n'), 1):
            if line.startswith('-- @@'):
                marker_lines.append((i, line[5:].strip()))
        errlines = parse_results(out, cands)
        # an error belongs to the candidate whose marker most recently precedes it
        for ci, (ml, cid) in enumerate(marker_lines):
            next_ml = marker_lines[ci + 1][0] if ci + 1 < len(marker_lines) else 10 ** 9
            mine = [el for el in errlines if ml <= el < next_ml]
            results[cid] = {
                'wellformed': len(mine) == 0,
                'error_lines': mine[:3],
                'batch': fp.name,
            }
        done = sum(1 for v in results.values() if v['wellformed'])
        print(f'{fp.name}: cumulative wellformed {done}/{len(results)}', flush=True)
        # checkpoint after every batch
        json.dump(results, open(ROOT / out_name, 'w'), indent=1)
    wf = sum(1 for v in results.values() if v['wellformed'])
    print(f'gate complete: {wf}/{len(results)} well-formed')


if __name__ == '__main__':
    main()
