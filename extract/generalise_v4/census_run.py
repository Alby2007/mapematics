"""Brief 12 C1+C2: census gate and tier runner.

Gate: batch-compile every candidate as `example : stmt := by sorry`, strict
zero-error attribution per candidate (fixtures validated: field-division on
polynomials over CommRing and unknown identifiers both error).

Tiers: for each gated candidate, one batch file containing:
  TIER1-EXACT  — exact? on the weakened statement (library search)
  TIER1-AESOP  — aesop on the weakened statement
  TIER2 blocks — probe instantiations x witness x frozen tactic list

Compiles with parallel lean processes (independent batch files), attributes
errors to tagged blocks, logs every attempt with identical timeouts.

Identical treatment: every candidate gets the same tier-1 tactics, the same
witness-probe instantiation procedure, the same frozen tactic list, the same
timeouts. Nothing is per-candidate except the statement itself.
"""
import json
import os
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(__file__))
sys.stdout.reconfigure(encoding='utf-8', errors='replace')

import tier2
import tier2_run

ROOT = tier2_run.ROOT
LAKE = tier2_run.LAKE
LEAN_DIR = tier2_run.LEAN_DIR
ELAN_HOME = tier2_run.ELAN_HOME

TACTICS = json.load(open(os.path.join(ROOT, 'data/generalise_v4/tactics.json'), encoding='utf-8'))['frozen_tactic_list']
WITNESSES = [json.loads(l) for l in open(os.path.join(ROOT, 'data/generalise_v4/witnesses.jsonl'), encoding='utf-8')]

GATE_BATCH = 15
PARALLEL = 6
COMPILE_TIMEOUT = 900


def compile_file(relpath):
    env = dict(os.environ)
    env['ELAN_HOME'] = ELAN_HOME
    env['PYTHONIOENCODING'] = 'utf-8'
    t0 = time.time()
    try:
        p = subprocess.run([LAKE, 'env', 'lean', '-D', 'maxErrors=1000000', relpath], capture_output=True, text=True,
                           encoding='utf-8', errors='replace', timeout=COMPILE_TIMEOUT,
                           env=env, cwd=LEAN_DIR)
        out = (p.stdout or '') + (p.stderr or '')
    except subprocess.TimeoutExpired:
        out = 'TIMEOUT'
    return relpath, out, time.time() - t0


def errlines_by_file(out):
    return sorted(int(m.group(1)) for m in re.finditer(r'\.lean:(\d+):\d+: error', out))


# ---------- gate ----------

def write_gate_batches(rows, outdir):
    os.makedirs(outdir, exist_ok=True)
    files = []
    for bi in range(0, len(rows), GATE_BATCH):
        chunk = rows[bi:bi + GATE_BATCH]
        lines = ['import Mathlib', 'set_option maxErrors 1000000', '']
        for i, c in enumerate(chunk):
            lines.append(f'-- @@{c["gate_id"]}')
            stmt = c['weakened_stmt']
            lines.append(f'example : {stmt} := by sorry')
            lines.append('')
        fp = os.path.join(outdir, f'gate_{bi // GATE_BATCH:03d}.lean')
        open(fp, 'w', encoding='utf-8', newline='\n').write('\n'.join(lines))
        files.append(fp)
    return files


def gate(rows, outdir):
    files = write_gate_batches(rows, outdir)
    rels = [os.path.relpath(f, LEAN_DIR) for f in files]
    verdicts = {}
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=PARALLEL) as ex:
        for relpath, out, dt in ex.map(compile_file, rels):
            src = open(os.path.join(LEAN_DIR, relpath), encoding='utf-8').read()
            lines = src.split('\n')
            idline = {}
            for i, l in enumerate(lines, 1):
                m = re.match(r'-- @@(\S+)', l)
                if m:
                    idline[i] = m.group(1)
            ids = sorted(idline)
            errs = errlines_by_file(out)
            for idx, start in enumerate(ids):
                end = ids[idx + 1] if idx + 1 < len(ids) else len(lines) + 2
                block_errs = [e for e in errs if start <= e < end]
                verdicts[idline[start]] = 'pass' if not block_errs else 'fail'
    print(f'gate: {sum(1 for v in verdicts.values() if v == "pass")}/{len(verdicts)} pass '
          f'in {time.time() - t0:.0f}s')
    return verdicts


# ---------- tier blocks ----------

def tier1_blocks(cand):
    stmt = cand['weakened_stmt']
    return [
        ('TIER1-EXACT', f'example : {stmt} := by\n  exact?'),
        ('TIER1-AESOP', f'example : {stmt} := by\n  aesop'),
    ]


def witness_applies(cand, w):
    """A witness applies if instantiation succeeds (the candidate's typeclass
    requirements can plausibly be met). The instantiation engine drops the
    candidate's instance binders; elaboration failure is a logged miss, so
    application is permissive — identical treatment for all candidates."""
    return True


def tier2_blocks(cand):
    """Generate probe-mode tier-2 blocks for every witness x probe-combination.
    Probe selection: probes are keyed by binder NAME in the statement; every
    probe value for a matching name is tried (cartesian across binders is
    capped by design: probe lists are short)."""
    blocks = []
    stmt = cand['weakened_stmt']
    prefix, body, report = tier2.instantiate(stmt, 'DUMMY') if False else (None, None, None)
    # parse the statement once
    binders, body0 = tier2.parse_statement(stmt)
    typevars = [b for b in binders if b['kind'] == 'type']
    if not typevars:
        return blocks
    if len(typevars) != 1 or len(typevars[0]['names']) != 1:
        # INSTANTIATION-COMPLETENESS guard: the frozen witness design instantiates
        # exactly one type variable. Multi-variable statements (e.g. F/K/L algebra
        # towers) would leave free type identifiers in the body — a hit on such a
        # block would not be a ground instance of the frozen weakened statement
        # (auto-implicit capture made several compile vacuously in invalid run 2).
        # Out of tier-2 scope by frozen design; they remain reachable by tier 1.
        return blocks
    tv = typevars[0]['names'][0] if typevars[0]['names'] else None
    for w in WITNESSES:
        wtype = w['type_expr']
        prefix, body, rep = tier2.instantiate(stmt, wtype)
        if prefix is None and body is None:
            continue
        ibinders, _ = tier2.parse_statement('∀ ' + prefix + ', True') if prefix else ([], '')
        vbinders = [b for b in ibinders if b['kind'] == 'value']
        # probe assignment: for each value binder, candidate probe values from the witness
        probe_options = []
        for b in vbinders:
            # COMPLETE-assignment rule: a binder group is probeable only if EVERY
            # name in it has a probe value. Partial assignment produced wrong-arity
            # existential witnesses (vacuous hits) — caught in post-run verification.
            grp = []
            complete = bool(b['names'])
            for n in b['names']:
                if n in w.get('probes', {}):
                    grp.append((n, w['probes'][n]))
                else:
                    complete = False
            probe_options.append(grp if complete else [])
        if any(not o for o in probe_options) and vbinders:
            # some binder has no probes — try probeless instantiation only when no value binders
            combos = []
        else:
            combos = [[]]
            for opts in probe_options:
                newc = []
                for base in combos:
                    for n, vlist in opts:
                        for v in vlist:
                            newc.append(base + [v])
                combos = newc[:6]  # cap combinations per witness per candidate
        if not vbinders:
            combos = [[]]
        vprefix = ' '.join(b['raw'] for b in vbinders)
        exists_part = f'∃ {vprefix}, ¬ ({body})' if vprefix else f'¬ ({body})'
        pre = w.get('instance_prelude')
        for ci, values in enumerate(combos):
            for t in TACTICS:
                taclines = []
                if pre:
                    taclines.append('  ' + pre)
                if values:
                    taclines.append('  refine ⟨' + ', '.join(values) + ', ?_⟩')
                elif vbinders:
                    taclines.append('  refine ⟨' + ', '.join('_' for _ in vbinders) + ', ?_⟩')
                taclines.append('  ' + t)
                lean = f'example : {exists_part} := by\n' + '\n'.join(taclines)
                blocks.append((f'TIER2-{w["id"]}-c{ci}|{t}', lean, w['id'], values, t))
    return blocks


def write_candidate_file(cand, outdir):
    lines = ['import Mathlib', 'set_option maxErrors 1000000', 'open Polynomial', 'open scoped Quaternion', '']
    tags = []
    for tag, lean in tier1_blocks(cand):
        lines.append(f'-- TAG: {tag}')
        lines.append(lean)
        lines.append('')
        tags.append(tag)
    t2meta = {}
    for tag, lean, wid, values, tactic in tier2_blocks(cand):
        lines.append(f'-- TAG: {tag}')
        lines.append(lean)
        lines.append('')
        tags.append(tag)
        t2meta[tag] = {'witness': wid, 'probes': values, 'tactic': tactic}
    safe = re.sub(r'[^A-Za-z0-9_-]', '_', cand['gate_id'])[:120]
    fp = os.path.join(outdir, f'cand_{safe}.lean')
    open(fp, 'w', encoding='utf-8', newline='\n').write('\n'.join(lines))
    return fp, tags, t2meta


def attribute(out, tags, srctext):
    if out.strip() == 'TIMEOUT' or 'maximum number of errors' in out:
        # a truncated compile contains no valid per-block information: never count hits
        return {t: 'invalid_truncated' for t in tags}
    lines = srctext.split('\n')
    tagline = {}
    for i, l in enumerate(lines, 1):
        m = re.match(r'-- TAG: (.+)', l)
        if m:
            tagline[i] = m.group(1)
    ts = sorted(tagline)
    errs = sorted(int(m.group(1)) for m in re.finditer(r'\.lean:(\d+):\d+: error', out))
    res = {}
    for idx, start in enumerate(ts):
        end = ts[idx + 1] if idx + 1 < len(ts) else len(lines) + 2
        be = [e for e in errs if start <= e < end]
        res[tagline[start]] = 'hit' if not be else 'fail'
    return res
