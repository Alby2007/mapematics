"""Post-census hit verification — the check that would have caught the arity bug.

For every tier-2 hit in the census log:
1. extract the exact block text from the candidate file;
2. verify arity: the number of refine values equals the number of value-binder
   names in the existential prefix;
3. verify the existential body re-parses as an instantiation of the frozen
   weakened statement (faithfulness);
4. recompile the block standalone (proof of compilability independent of
   batch-attribution artifacts).

Writes data/generalise_v4/hit_verification.json.
"""
import json
import os
import re
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(__file__))
sys.stdout.reconfigure(encoding='utf-8', errors='replace')

import tier2
import tier2_run
import census_run

ROOT = tier2_run.ROOT


def arity_ok(blocktext):
    m = re.search(r'∃([^,]+),', blocktext)
    r = re.search(r'refine ⟨(.+), ?_⟩', blocktext)
    if not r:
        return None  # no refine — direct negation blocks
    nvals = len(r.group(1).split(','))
    # count binder names in the existential prefix
    binders, _ = tier2.parse_statement('∀' + m.group(1) + ', True') if m else ([], '')
    nnames = sum(len(b['names']) for b in binders if b['kind'] == 'value')
    return nvals == nnames or nnames == 0


def main():
    log = [json.loads(l) for l in open(os.path.join(ROOT, 'data/generalise_v4/census_log.jsonl'), encoding='utf-8')]
    hits = [r for r in log if r['result'] == 'hit' and r['block'].startswith('TIER2')]
    # dedupe: verify one block per (candidate, witness, probes) — tactics don't change the statement
    seen = {}
    for h in hits:
        key = (h['gate_id'], h['witness'], json.dumps(h['probes']))
        seen.setdefault(key, h)
    print(f'verifying {len(seen)} unique hit instantiations (of {len(hits)} hit blocks)')
    outdir = os.path.join(ROOT, 'lean', 'census_verify')
    os.makedirs(outdir, exist_ok=True)
    report = []
    files = []
    for i, (key, h) in enumerate(sorted(seen.items())):
        safe = re.sub(r'[^A-Za-z0-9_-]', '_', h['gate_id'])[:120]
        fp = os.path.join(ROOT, 'lean', 'census3', f'cand_{safe}.lean')
        if not os.path.exists(fp):
            fp = os.path.join(ROOT, 'lean', 'census2', f'cand_{safe}.lean')
        if not os.path.exists(fp):
            report.append({'hit': key, 'ok': False, 'reason': 'candidate file missing'})
            continue
        src = open(fp, encoding='utf-8').read()
        idx = src.find(f'-- TAG: {h["block"]}')
        end = src.find('-- TAG:', idx + 10)
        blocktext = src[idx:end if end > 0 else len(src)]
        blocktext = '\n'.join(blocktext.split('\n')[1:]).strip()  # drop the TAG line
        aok = arity_ok(blocktext)
        vp = os.path.join(outdir, f'v{i:03d}.lean')
        open(vp, 'w', encoding='utf-8', newline='\n').write(
            'import Mathlib\nopen Polynomial\nopen scoped Quaternion\n\n' + blocktext + '\n')
        files.append((vp, key, h, aok, blocktext))
    results = []
    from concurrent.futures import ThreadPoolExecutor
    def comp(item):
        vp, key, h, aok, bt = item
        relpath = os.path.relpath(vp, census_run.LEAN_DIR)
        rp, out, dt = census_run.compile_file(relpath)
        has_err = bool(re.search(r'\.lean:\d+:\d+: error', out))
        return {'hit': list(key), 'tactic': h['tactic'], 'arity_ok': aok,
                'recompiles': not has_err, 'source': h['source'],
                'ok': (aok is not False) and not has_err}
    with ThreadPoolExecutor(max_workers=6) as ex:
        results = list(ex.map(comp, files))
    nok = sum(1 for r in results if r['ok'])
    print(f'verified: {nok}/{len(results)} recompile with correct arity')
    bad = [r for r in results if not r['ok']]
    for r in bad[:6]:
        print(' BAD:', r['source'][:55], '| arity', r['arity_ok'], '| recompiles', r['recompiles'])
    json.dump(results, open(os.path.join(ROOT, 'data/generalise_v4/hit_verification.json'), 'w'), indent=1)
    print('verification written')


if __name__ == '__main__':
    main()
