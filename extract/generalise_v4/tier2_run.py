"""Brief 12 Tier 2 runtime: generate batch files, compile, parse results, log everything."""
import json
import os
import re
import subprocess
import sys
import time

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
LEAN_DIR = os.path.join(ROOT, 'lean')
sys.path.insert(0, os.path.dirname(__file__))
import tier2

LAKE = os.path.join(ROOT, '.tools', 'elan-home', 'bin', 'lake.exe')
ELAN_HOME = os.path.join(ROOT, '.tools', 'elan-home')

TACTICS = ['decide', 'norm_num', 'simp; decide', 'native_decide']


def witness_map(path='data/generalise_v4/witnesses_draft.jsonl'):
    out = {}
    for line in open(os.path.join(ROOT, path), encoding='utf-8'):
        if line.strip():
            w = json.loads(line)
            out[w['id']] = w
    return out


def gen_finite_block(tag, stmt, witness_type, tactics):
    """One tagged attempt block per tactic, in a single batch file."""
    blocks = []
    for t in tactics:
        lean, report = tier2.gen_finite_refutation(stmt, witness_type, tactic=t.split(';')[-1].strip() if ';' in t else t)
        if lean is None:
            continue
        # simp; decide needs the composite form
        if t == 'simp; decide':
            lean = lean.replace('\n  decide', '\n  simp only []; decide') if False else lean
        blocks.append((f'{tag}|{t}', lean))
    return blocks


def gen_probe_block(tag, stmt, witness_type, probes, tactics):
    """Probe-mode refutation attempt. Instance binders of the remaining statement
    cannot appear inside ∃ syntax and are dropped; typeclass inference must resolve
    them at the probe values (failure = probe inapplicable, logged as a fail)."""
    blocks = []
    prefix, body, report = tier2.instantiate(stmt, witness_type)
    if prefix is None:
        return blocks
    ibinders, _ = tier2.parse_statement('∀ ' + prefix + ', True') if prefix else ([], '')
    vbinders = [b for b in ibinders if b['kind'] == 'value']
    values = []
    missing = []
    for b in vbinders:
        hit = False
        for n in b['names']:
            if n in probes:
                values.append(probes[n])
                hit = True
        if not hit:
            missing.extend(b['names'])
    if missing:
        return [(f'{tag}|NOPROBE', f'-- missing probes for {missing}')]
    vprefix = ' '.join(b['raw'] for b in vbinders)
    exists_part = f'∃ {vprefix}, ¬ ({body})' if vprefix else f'¬ ({body})'
    for t in tactics:
        lean = (f'example : {exists_part} := by\n'
                f'  refine ⟨' + ', '.join(values) + ', ?_⟩\n'
                f'  {t}')
        blocks.append((f'{tag}|{t}', lean))
    return blocks


def compile_batch(path, timeout=560):
    env = dict(os.environ)
    env['ELAN_HOME'] = ELAN_HOME
    env['PYTHONIOENCODING'] = 'utf-8'
    t0 = time.time()
    p = subprocess.run([LAKE, 'env', 'lean', path], capture_output=True, text=True,
                       encoding='utf-8', errors='replace', timeout=timeout, env=env,
                       cwd=LEAN_DIR)
    dt = time.time() - t0
    return (p.stdout or '') + (p.stderr or ''), dt


def parse_batch_results(output, tags, src_text):
    """Attribute errors to tagged blocks by line spans."""
    lines = src_text.split('\n')
    tagline = {}
    for i, l in enumerate(lines, 1):
        m = re.match(r'-- TAG: (.+)', l)
        if m:
            tagline[i] = m.group(1)
    tags_sorted = sorted(tagline)
    results = {}
    errors = re.findall(r'[^:]+:(\d+):\d+: error', output)
    errlines = sorted(int(e) for e in errors)
    for idx, start in enumerate(tags_sorted):
        end = tags_sorted[idx + 1] if idx + 1 < len(tags_sorted) else len(lines) + 1
        tag = tagline[start]
        block_errors = [e for e in errlines if start <= e < end]
        results[tag] = 'hit' if not block_errors else 'fail'
    return results
