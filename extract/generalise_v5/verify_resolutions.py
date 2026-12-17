"""Brief 13: BATCHED faithfulness verification — multiple example-checks per compile."""
import json
import os
import re
import subprocess
import sys

sys.stdout.reconfigure(encoding='utf-8', errors='replace')

ELAN = os.path.abspath('.tools/elan-home/bin/lake.exe')
ENV = dict(os.environ, ELAN_HOME=os.path.abspath('.tools/elan-home'))

def compile_file(relpath):
    r = subprocess.run([ELAN, 'env', 'lean', '-D', 'maxErrors=1000000', relpath],
                       capture_output=True, text=True, cwd='lean', env=ENV, timeout=600)
    return r.stdout + r.stderr

def main():
    arms = [json.loads(l) for l in open('data/generalise_v4/agent_arms.jsonl', encoding='utf-8')]
    recs = [json.loads(l) for l in open('data/generalise_v5/agent_log.jsonl', encoding='utf-8')]
    ends = {r['seq']: r for r in recs if r.get('event') == 'end'}
    proofs = [(seq, next(a for a in arms if a['seq'] == seq)) for seq, e in sorted(ends.items())
              if e['outcome'] == 'resolved_proof']
    # one batch file: include each pos file, then example-checks with unique namespaces
    lines = ['import Mathlib', 'open Polynomial Ideal', '']
    decls = []
    for seq, arm in proofs:
        src = open(f'lean/generalise_v5/agent/pos{seq:03d}.lean', encoding='utf-8').read()
        src = re.sub(r'^import Mathlib.*$', '', src, flags=re.M)
        src = re.sub(r'^open Polynomial.*$', '', src, flags=re.M)
        lines.append(f'namespace Batch{seq}')
        lines.append(src)
        lines.append(f'end Batch{seq}')
        decls.append((seq, arm['weakened_stmt']))
    for seq, frozen in decls:
        lines.append(f'example : {frozen} := Batch{seq}.pos{seq}_proof')
    fp = os.path.join('lean', 'generalise_v5', 'agent', '_verify_batch.lean')
    with open(fp, 'w', encoding='utf-8', newline='\n') as f:
        f.write('\n'.join(lines) + '\n')
    out = compile_file('generalise_v5/agent/_verify_batch.lean')
    os.remove(fp)
    # parse which examples errored
    errlines = re.findall(r'_verify_batch\.lean:(\d+):\d+:\s*error[^\n]*', out)
    errtext = out
    filelines = lines
    # map line numbers to seqs
    seqlines = {}
    for i, l in enumerate(filelines, 1):
        m = re.match(r'example : .* := Batch(\d+)\.', l)
        if m:
            seqlines[i] = int(m.group(1))
    failed = {seqlines[int(el)] for el in errlines if int(el) in seqlines}
    rows = []
    for seq, _ in decls:
        rows.append({'seq': seq, 'faithfulness': 'FAILED' if seq in failed else 'verified'})
        print(f"pos{seq}: {'FAILED' if seq in failed else 'verified'}")
    unknown_errs = [el for el in errlines if int(el) not in seqlines]
    if unknown_errs:
        print('errors in declaration bodies themselves (lines):', unknown_errs[:5])
        print('sample:', errtext[:400])
    with open('data/generalise_v5/faithfulness_report.jsonl', 'w', encoding='utf-8', newline='\n') as f:
        for r in rows:
            f.write(json.dumps(r) + '\n')

if __name__ == '__main__':
    main()
