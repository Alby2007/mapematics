"""Brief 12 Tier 2 calibration driver.

Generates batch Lean files for the calibration spec, compiles them against the
pinned toolchain, attributes errors to tagged blocks, and writes per-attempt
logs to data/generalise_v4/. Calibration is explicitly NOT frozen (the census
is); this driver exists so calibration iterations are reproducible.
"""
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(__file__))
sys.stdout.reconfigure(encoding='utf-8', errors='replace')

import tier2
import tier2_run

ROOT = tier2_run.ROOT

# The candidate tactic list. What survives calibration becomes the frozen list.
# native_decide is tagged weaker-evidence per the brief and always recorded.
BASE_TACTICS = ['decide', 'native_decide', 'norm_num', 'simp', 'aesop', 'tauto',
                'simp [orderOf_zero]', 'norm_num [orderOf_zero]',
                'simp_all [orderOf_zero, orderOf_one]']

# Per-row extra tactic chains under evaluation (same chains for every probe of
# the row; nothing row-specific in the *tactic*, only in probe data).
EXTRA_TACTICS = {
    'cal-2-orderOf-dvd-card': [
        'norm_num [orderOf_eq_zero_iff\']',
        'simp [orderOf_eq_zero_iff\']',
    ],
    'cal-3-isOfFinOrder': [
        'simp [isOfFinOrder_iff_pow_eq_one]',
        'simp [orderOf_eq_zero_iff\']',
    ],
    'cal-5-isdomain-iff-prime': [
        'simp [Ideal.IsPrime]',
    ],
}

# Probe values needing literal quaternion elements (no Quaternion.i/j constants
# exist in the pin; elements are structure literals re/imI/imJ/imK).
PROBE_FIXES = {
    'cal-7-xsubc-quaternion': {
        'p': '(Polynomial.C (\u27e80, 1, 0, 0\u27e9 : Quaternion \u211a) * Polynomial.X)',
        'a': '(\u27e80, 0, 1, 0\u27e9 : Quaternion \u211a)',
    },
    'cal-6-card-roots': {
        'p': '(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8))',
    },
}

# Extra probe variants: rows where the default probe may not be the refuting one.
EXTRA_PROBE_SETS = [
    # x = 2 in ZMod 4: a non-unit whose powers never reach 1 either
    {'row': 'cal-2-orderOf-dvd-card', 'suffix': 'x2', 'probes': {'x': '(2 : ZMod 4)'}},
    {'row': 'cal-2-orderOf-dvd-card', 'suffix': 'x0', 'probes': {'x': '(0 : ZMod 4)'}},
]


def main():
    spec = json.load(open(os.path.join(ROOT, 'data/generalise_v4/calibration_spec.json'), encoding='utf-8'))
    # cal-4 variant: the brief's intent is 'ZMod 2 as a group with zero'; test the
    # GroupWithZero weakening alongside the as-written DivisionMonoid one
    for row in list(spec):
        if row['id'] == 'cal-4-cauchy':
            import copy
            v = copy.deepcopy(row)
            v['id'] = 'cal-4-cauchy-gwz'
            v['weakened_stmt'] = row['weakened_stmt'].replace('DivisionMonoid', 'GroupWithZero')
            spec.append(v)
    wm = tier2_run.witness_map()
    blocks = []
    for row in spec:
        tactics = BASE_TACTICS + EXTRA_TACTICS.get(row['id'], [])
        w = wm[row['witness']]
        if row['mode'] == 'finite':
            blocks += tier2_run.gen_finite_block(row['id'], row['weakened_stmt'], w['type_expr'], tactics)
            # finite-mode rows also get probe-mode blocks where probe sets exist,
            # since kernel decide cannot reduce noncomputable definitions like orderOf
            for extra in EXTRA_PROBE_SETS:
                if extra['row'] == row['id']:
                    blocks += tier2_run.gen_probe_block(
                        row['id'] + '-' + extra['suffix'], row['weakened_stmt'],
                        w['type_expr'], extra['probes'], tactics)
        else:
            probes = dict(row.get('probes', {}))
            probes.update(PROBE_FIXES.get(row['id'], {}))
            blocks += tier2_run.gen_probe_block(row['id'], row['weakened_stmt'], w['type_expr'], probes, tactics)
            for extra in EXTRA_PROBE_SETS:
                if extra['row'] == row['id']:
                    probes2 = dict(probes)
                    probes2.update(extra['probes'])
                    blocks += tier2_run.gen_probe_block(
                        row['id'] + '-' + extra['suffix'], row['weakened_stmt'],
                        w['type_expr'], probes2, tactics)
    header = ['import Mathlib', 'open Polynomial', 'open scoped Quaternion', '']
    lines = list(header)
    for tag, lean in blocks:
        lines.append(f'-- TAG: {tag}')
        lines.append(lean)
        lines.append('')
    src = '\n'.join(lines)
    batch_path = os.path.join(ROOT, 'lean', 'tier2', 'cal_batch4.lean')
    os.makedirs(os.path.dirname(batch_path), exist_ok=True)
    open(batch_path, 'w', encoding='utf-8', newline='\n').write(src)
    print(f'batch written: {len(blocks)} blocks')

    out, dt = tier2_run.compile_batch(batch_path)
    print(f'compile time: {dt:.1f}s')
    results = tier2_run.parse_batch_results(out, [t for t, _ in blocks], src)

    # per-row rollup: a row is calibrated if ANY of its blocks hit
    rows = {}
    for tag, res in sorted(results.items()):
        rowid = tag.split('|')[0].rsplit('-x', 1)[0] if '-x' in tag.split('|')[0] else tag.split('|')[0]
        rows.setdefault(rowid, []).append((tag, res))
    log = {'compile_time_s': dt, 'attempts': [], 'rows': {}}
    for rowid, items in sorted(rows.items()):
        hits = [t for t, r in items if r == 'hit']
        log['rows'][rowid] = {'hit': bool(hits), 'hit_blocks': hits,
                              'n_attempts': len(items)}
        mark = 'HIT ' if hits else 'fail'
        print(f'{mark} {rowid} ({len(hits)}/{len(items)} blocks hit)')
    for tag, res in sorted(results.items()):
        log['attempts'].append({'tag': tag, 'result': res})
    open(os.path.join(ROOT, 'data/generalise_v4/calibration_iter4.json'), 'w', encoding='utf-8').write(
        json.dumps(log, indent=1))
    # dump first error per failing block for diagnosis
    errdump = open(os.path.join(ROOT, 'data/generalise_v4/calibration_iter4_errors.txt'), 'w', encoding='utf-8')
    errdump.write(out)
    errdump.close()
    print('logs written')


if __name__ == '__main__':
    main()

def iter5():
    """Iteration 5: targeted chains for the families with diagnosed obstructions."""
    spec = json.load(open(os.path.join(ROOT, 'data/generalise_v4/calibration_spec.json'), encoding='utf-8'))
    wm = tier2_run.witness_map()
    rows = {r['id']: r for r in spec}
    blocks = []
    # cal-2: probe zero written as Zero.zero so orderOf_zero matches syntactically
    chains2 = ['rw [orderOf_zero]; decide', 'rw [orderOf_zero]; norm_num',
               'rw [orderOf_zero]', 'norm_num [orderOf_zero]', 'simp [orderOf_zero]',
               'show ¬ ((0 : ℕ) ∣ 4) from by decide']
    blocks += tier2_run.gen_probe_block('cal-2-xzz', rows['cal-2-orderOf-dvd-card']['weakened_stmt'],
                                        'ZMod 4', {'x': '(Zero.zero : ZMod 4)'}, chains2)
    # cal-5: definition-unfolding chains
    chains5 = ['unfold Ideal.IsPrime; tauto', 'simp only [Ideal.IsPrime]; tauto',
               'rw [iff_def]; tauto', 'intro h; exact h.1 rfl',
               'intro h; exact absurd h.2 (by exact fun hp => hp.1 rfl)',
               'norm_num [Ideal.IsPrime]']
    blocks += tier2_run.gen_probe_block('cal-5b', rows['cal-5-isdomain-iff-prime']['weakened_stmt'],
                                        'ZMod 2', {'I': '⊤'}, chains5)
    # cal-1: explicit transposition-generated subgroup probe
    chains1 = ['decide', 'norm_num', 'simp [Subgroup.Normal]', 'aesop']
    blocks += tier2_run.gen_probe_block('cal-1-zpowers', rows['cal-1-subgroup-normal']['weakened_stmt'],
                                        'Equiv.Perm (Fin 3)', {'H': 'Subgroup.zpowers (Equiv.swap 0 1)'},
                                        chains1)
    header = ['import Mathlib', 'open Polynomial', 'open scoped Quaternion', '']
    lines = list(header)
    for tag, lean in blocks:
        lines.append(f'-- TAG: {tag}')
        lines.append(lean)
        lines.append('')
    src = '\n'.join(lines)
    batch_path = os.path.join(ROOT, 'lean', 'tier2', 'cal_batch5.lean')
    open(batch_path, 'w', encoding='utf-8', newline='\n').write(src)
    print(f'iter5 batch: {len(blocks)} blocks')
    out, dt = tier2_run.compile_batch(batch_path)
    print(f'compile: {dt:.1f}s')
    open(os.path.join(ROOT, 'data/generalise_v4/calibration_iter5_errors.txt'), 'w', encoding='utf-8').write(out)
    results = tier2_run.parse_batch_results(out, [t for t, _ in blocks], src)
    for tag, res in sorted(results.items()):
        print(('HIT ' if res == 'hit' else 'fail'), tag)


if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'iter5':
    iter5()


def iter6():
    """Iteration 6: corrected probes and isPrime_iff rewrite chains."""
    spec = json.load(open(os.path.join(ROOT, 'data/generalise_v4/calibration_spec.json'), encoding='utf-8'))
    wm = tier2_run.witness_map()
    rows = {r['id']: r for r in spec}
    blocks = []
    chains2 = ['rw [orderOf_zero]; norm_num', 'rw [orderOf_zero]; decide',
               'rw [orderOf_zero]; simp', 'rw [orderOf_zero]; norm_num [Nat.card]']
    blocks += tier2_run.gen_probe_block('cal-2-x0num', rows['cal-2-orderOf-dvd-card']['weakened_stmt'],
                                        'ZMod 4', {'x': '(0 : ZMod 4)'}, chains2)
    chains5 = ['rw [Ideal.isPrime_iff]; aesop', 'simp only [Ideal.isPrime_iff]; aesop',
               'intro h; exact (h.mp inferInstance).1 rfl',
               'rw [Ideal.isPrime_iff]; simp only [top_ne_top, false_and]; aesop',
               'rw [Ideal.isPrime_iff]; tauto']
    blocks += tier2_run.gen_probe_block('cal-5c', rows['cal-5-isdomain-iff-prime']['weakened_stmt'],
                                        'ZMod 2', {'I': '⊤'}, chains5)
    header = ['import Mathlib', 'open Polynomial', 'open scoped Quaternion', '']
    lines = list(header)
    for tag, lean in blocks:
        lines.append(f'-- TAG: {tag}')
        lines.append(lean)
        lines.append('')
    src = '\n'.join(lines)
    batch_path = os.path.join(ROOT, 'lean', 'tier2', 'cal_batch6.lean')
    open(batch_path, 'w', encoding='utf-8', newline='\n').write(src)
    print(f'iter6 batch: {len(blocks)} blocks')
    out, dt = tier2_run.compile_batch(batch_path)
    print(f'compile: {dt:.1f}s')
    open(os.path.join(ROOT, 'data/generalise_v4/calibration_iter6_errors.txt'), 'w', encoding='utf-8').write(out)
    results = tier2_run.parse_batch_results(out, [t for t, _ in blocks], src)
    for tag, res in sorted(results.items()):
        print(('HIT ' if res == 'hit' else 'fail'), tag)
    errcount = len(re.findall(r'cal_batch6\.lean:(\d+):\d+: error', out))
    print('total error lines:', errcount)


if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'iter6':
    iter6()


def iter7():
    """Iteration 7: cal-2 explicit-type rw; cal-4 instance diagnosis; cal-6/7 first serious attempts."""
    spec = json.load(open(os.path.join(ROOT, 'data/generalise_v4/calibration_spec.json'), encoding='utf-8'))
    wm = tier2_run.witness_map()
    rows = {r['id']: r for r in spec}
    blocks = []
    chains2 = ['rw [orderOf_zero (ZMod 4)]; norm_num', 'rw [orderOf_zero (ZMod 4)]; decide',
               'simp only [orderOf_zero (ZMod 4)]; norm_num',
               'have hz : orderOf (0 : ZMod 4) = 0 := orderOf_zero (ZMod 4); rw [hz]; norm_num',
               'norm_num [orderOf_zero (ZMod 4)]', 'simp [orderOf_zero (ZMod 4)]']
    blocks += tier2_run.gen_probe_block('cal-2-x0e', rows['cal-2-orderOf-dvd-card']['weakened_stmt'],
                                        'ZMod 4', {'x': '(0 : ZMod 4)'}, chains2)
    header = ['import Mathlib', 'open Polynomial', 'open scoped Quaternion', '']
    lines = list(header)
    for tag, lean in blocks:
        lines.append(f'-- TAG: {tag}')
        lines.append(lean)
        lines.append('')
    src = chr(10).join(lines)
    batch_path = os.path.join(ROOT, 'lean', 'tier2', 'cal_batch7.lean')
    open(batch_path, 'w', encoding='utf-8', newline=chr(10)).write(src)
    print(f'iter7 batch: {len(blocks)} blocks')
    out, dt = tier2_run.compile_batch(batch_path)
    print(f'compile: {dt:.1f}s')
    open(os.path.join(ROOT, 'data/generalise_v4/calibration_iter7_errors.txt'), 'w', encoding='utf-8').write(out)
    results = tier2_run.parse_batch_results(out, [t for t, _ in blocks], src)
    for tag, res in sorted(results.items()):
        print(('HIT ' if res == 'hit' else 'fail'), tag)


if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'iter7':
    iter7()


def iter8():
    """Iteration 8: witness instance prelude mechanism for ZMod Fact instances."""
    spec = json.load(open(os.path.join(ROOT, 'data/generalise_v4/calibration_spec.json'), encoding='utf-8'))
    rows = {r['id']: r for r in spec}
    blocks = []
    # prelude: haveI lines injected after 'by' — witness-library instance data
    chains2 = [('prelude:haveI : Fact (1 < 4) := ⟨by norm_num⟩; rw [orderOf_zero]; norm_num'),
               ('prelude:haveI : Fact (1 < 4) := ⟨by decide⟩; rw [orderOf_zero]; norm_num'),
               ('prelude:haveI : Nontrivial (ZMod 4) := ZMod.nontrivial 4; rw [orderOf_zero]; norm_num'),
               ('prelude:haveI : Fact (1 < 4) := ⟨by norm_num⟩; rw [orderOf_zero]; decide')]
    for ch in chains2:
        pre, tac = ch.split(':', 1)
        pre = pre.replace('prelude', '').strip()
        blocks2 = tier2_run.gen_probe_block('cal-2-x0p', rows['cal-2-orderOf-dvd-card']['weakened_stmt'],
                                            'ZMod 4', {'x': '(0 : ZMod 4)'}, ['TACPLACEHOLDER'])
        for tag, lean in blocks2:
            lean2 = lean.replace('TACPLACEHOLDER', pre + '; ' + tac)
            blocks.append((tag.replace('|TACPLACEHOLDER', '|' + tac[:30]), lean2))
    header = ['import Mathlib', 'open Polynomial', 'open scoped Quaternion', '']
    lines = list(header)
    for tag, lean in blocks:
        lines.append(f'-- TAG: {tag}')
        lines.append(lean)
        lines.append('')
    src = chr(10).join(lines)
    batch_path = os.path.join(ROOT, 'lean', 'tier2', 'cal_batch8.lean')
    open(batch_path, 'w', encoding='utf-8', newline=chr(10)).write(src)
    print(f'iter8 batch: {len(blocks)} blocks')
    out, dt = tier2_run.compile_batch(batch_path)
    print(f'compile: {dt:.1f}s')
    open(os.path.join(ROOT, 'data/generalise_v4/calibration_iter8_errors.txt'), 'w', encoding='utf-8').write(out)
    results = tier2_run.parse_batch_results(out, [t for t, _ in blocks], src)
    for tag, res in sorted(results.items()):
        print(('HIT ' if res == 'hit' else 'fail'), tag)
    poss = [m for m in re.finditer(r'cal_batch8\.lean:(\d+):(\d+): error', out)]
    for i, m in enumerate(poss[:5]):
        endpos = poss[i+1].start() if i+1 < len(poss) else len(out)
        print(out[m.start():endpos][:200].replace(chr(10), ' // ')[:190])


if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'iter8':
    iter8()


def iter9():
    """Iteration 9: cal-4 repaired-existential attempts + polynomial cheap shots."""
    spec = json.load(open(os.path.join(ROOT, 'data/generalise_v4/calibration_spec.json'), encoding='utf-8'))
    rows = {r['id']: r for r in spec}
    blocks = []
    # cal-4 gwz with typed inner existential (extraction repair) — probe mode on p
    stmt4g = rows['cal-4-cauchy']['weakened_stmt'].replace('DivisionMonoid', 'GroupWithZero')
    stmt4g = stmt4g.replace('∃ x, orderOf', '∃ (x : G), orderOf')
    chains4 = ['haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; intro x hx; fin_cases x <;> simp_all [orderOf_zero, orderOf_one]',
               'haveI : Fact (1 < 2) := ⟨by decide⟩; norm_num',
               'haveI : Fact (1 < 2) := ⟨by decide⟩; aesop',
               'haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; aesop']
    blocks += tier2_run.gen_probe_block('cal-4gwzt', stmt4g, 'ZMod 2', {'p': '2'}, chains4)
    # cal-6 cheap shots: probe X^2-1 over ZMod 8
    chains6 = ['norm_num', 'decide', 'native_decide', 'aesop', 'simp']
    blocks += tier2_run.gen_probe_block('cal-6-cheap', rows['cal-6-card-roots']['weakened_stmt'],
                                        'ZMod 8', {'p': '(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8))'}, chains6)
    # cal-7 cheap shots: quaternion probes
    chains7 = ['norm_num', 'aesop', 'simp', 'decide']
    blocks += tier2_run.gen_probe_block('cal-7-cheap', rows['cal-7-xsubc-quaternion']['weakened_stmt'],
                                        'Quaternion ℚ', {'p': '(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X)',
                                                            'a': '(⟨0, 0, 1, 0⟩ : Quaternion ℚ)'}, chains7)
    header = ['import Mathlib', 'open Polynomial', 'open scoped Quaternion', '']
    lines = list(header)
    for tag, lean in blocks:
        lines.append(f'-- TAG: {tag}')
        lines.append(lean)
        lines.append('')
    src = chr(10).join(lines)
    batch_path = os.path.join(ROOT, 'lean', 'tier2', 'cal_batch9.lean')
    open(batch_path, 'w', encoding='utf-8', newline=chr(10)).write(src)
    print(f'iter9 batch: {len(blocks)} blocks')
    out, dt = tier2_run.compile_batch(batch_path)
    print(f'compile: {dt:.1f}s')
    open(os.path.join(ROOT, 'data/generalise_v4/calibration_iter9_errors.txt'), 'w', encoding='utf-8').write(out)
    results = tier2_run.parse_batch_results(out, [t for t, _ in blocks], src)
    for tag, res in sorted(results.items()):
        print(('HIT ' if res == 'hit' else 'fail'), tag)
    poss = [m for m in re.finditer(r'cal_batch9\.lean:(\d+):(\d+): error', out)]
    for i, m in enumerate(poss[:6]):
        endpos = poss[i+1].start() if i+1 < len(poss) else len(out)
        print(out[m.start():endpos][:170].replace(chr(10), ' // ')[:160])


if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'iter9':
    iter9()


def iter10():
    spec = json.load(open(os.path.join(ROOT, 'data/generalise_v4/calibration_spec.json'), encoding='utf-8'))
    rows = {r['id']: r for r in spec}
    blocks = []
    stmt4g = rows['cal-4-cauchy']['weakened_stmt'].replace('DivisionMonoid', 'GroupWithZero')
    stmt4g = stmt4g.replace('∃ x, orderOf', '∃ (x : G), orderOf')
    pre = 'haveI : Fact (1 < 2) := ⟨by decide⟩; '
    chains4 = [pre + 'rw [not_imp]; refine ⟨by norm_num, ?_⟩; intro x; fin_cases x ⧘> simp_all [orderOf_zero, orderOf_one]',
               pre + 'rw [not_imp]; refine ⟨by norm_num, ?_⟩; intro x hx; fin_cases x ⧘> simp_all [orderOf_zero, orderOf_one]',
               pre + 'rw [not_imp]; refine ⟨by norm_num, ?_⟩; intro x; fin_cases x ⧘> norm_num [orderOf_zero, orderOf_one]',
               pre + 'rw [not_imp]; refine ⟨by norm_num, ?_⟩; intro x hx; fin_cases x ⧘> aesop']
    blocks += tier2_run.gen_probe_block('cal-4fin', stmt4g, 'ZMod 2', {'p': '2'}, chains4)
    chains6 = ['rw [Set.ncard_eq_toFinset_card]; norm_num', 'norm_num [Set.ncard_eq_toFinset_card]',
               'simp only [Set.ncard_eq_toFinset_card]; decide', 'aesop']
    blocks += tier2_run.gen_probe_block('cal-6-tf', rows['cal-6-card-roots']['weakened_stmt'],
                                        'ZMod 8', {'p': '(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8))'}, chains6)
    header = ['import Mathlib', 'open Polynomial', 'open scoped Quaternion', '']
    lines = list(header)
    for tag, lean in blocks:
        lines.append(f'-- TAG: {tag}')
        lines.append(lean)
        lines.append('')
    src = chr(10).join(lines)
    batch_path = os.path.join(ROOT, 'lean', 'tier2', 'cal_batch10.lean')
    open(batch_path, 'w', encoding='utf-8', newline=chr(10)).write(src)
    print(f'iter10 batch: {len(blocks)} blocks')
    out, dt = tier2_run.compile_batch(batch_path)
    print(f'compile: {dt:.1f}s')
    open(os.path.join(ROOT, 'data/generalise_v4/calibration_iter10_errors.txt'), 'w', encoding='utf-8').write(out)
    results = tier2_run.parse_batch_results(out, [t for t, _ in blocks], src)
    for tag, res in sorted(results.items()):
        print(('HIT ' if res == 'hit' else 'fail'), tag)
    poss = [m for m in re.finditer(r'cal_batch10\.lean:(\d+):(\d+): error', out)]
    for i, m in enumerate(poss[:5]):
        endpos = poss[i+1].start() if i+1 < len(poss) else len(out)
        print(out[m.start():endpos][:180].replace(chr(10), ' // ')[:170])


if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'iter10':
    iter10()


def iter11():
    spec = json.load(open(os.path.join(ROOT, 'data/generalise_v4/calibration_spec.json'), encoding='utf-8'))
    rows = {r['id']: r for r in spec}
    blocks = []
    stmt4g = rows['cal-4-cauchy']['weakened_stmt'].replace('DivisionMonoid', 'GroupWithZero')
    stmt4g = stmt4g.replace('∃ x, orderOf', '∃ (x : G), orderOf')
    pre = 'haveI : Fact (1 < 2) := ⟨by decide⟩; '
    semicolon = '<;>'
    chains4 = [pre + 'rw [not_imp]; refine ⟨by norm_num, ?_⟩; intro x hx; fin_cases x ' + semicolon + ' simp_all [orderOf_zero, orderOf_one]',
               pre + 'rw [not_imp]; refine ⟨by norm_num, ?_⟩; intro x; fin_cases x ' + semicolon + ' norm_num [orderOf_zero, orderOf_one]',
               pre + 'rw [not_imp]; refine ⟨by norm_num, ?_⟩; intro x hx; fin_cases x ' + semicolon + ' norm_num [orderOf_zero, orderOf_one]']
    blocks += tier2_run.gen_probe_block('cal-4fx', stmt4g, 'ZMod 2', {'p': '2'}, chains4)
    header = ['import Mathlib', 'open Polynomial', 'open scoped Quaternion', '']
    lines = list(header)
    for tag, lean in blocks:
        lines.append(f'-- TAG: {tag}')
        lines.append(lean)
        lines.append('')
    src = chr(10).join(lines)
    batch_path = os.path.join(ROOT, 'lean', 'tier2', 'cal_batch11.lean')
    open(batch_path, 'w', encoding='utf-8', newline=chr(10)).write(src)
    print(f'iter11 batch: {len(blocks)} blocks')
    out, dt = tier2_run.compile_batch(batch_path)
    print(f'compile: {dt:.1f}s')
    open(os.path.join(ROOT, 'data/generalise_v4/calibration_iter11_errors.txt'), 'w', encoding='utf-8').write(out)
    results = tier2_run.parse_batch_results(out, [t for t, _ in blocks], src)
    for tag, res in sorted(results.items()):
        print(('HIT ' if res == 'hit' else 'fail'), tag)
    poss = [m for m in re.finditer(r'cal_batch11\.lean:(\d+):(\d+): error', out)]
    for i, m in enumerate(poss[:4]):
        endpos = poss[i+1].start() if i+1 < len(poss) else len(out)
        print(out[m.start():endpos][:190].replace(chr(10), ' // ')[:180])


if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'iter11':
    iter11()


def iter12():
    spec = json.load(open(os.path.join(ROOT, 'data/generalise_v4/calibration_spec.json'), encoding='utf-8'))
    rows = {r['id']: r for r in spec}
    blocks = []
    stmt4g = rows['cal-4-cauchy']['weakened_stmt'].replace('DivisionMonoid', 'GroupWithZero')
    stmt4g = stmt4g.replace('∃ x, orderOf', '∃ (x : G), orderOf')
    pre = 'haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; push_neg; '
    chains4 = [pre + 'intro x; fin_cases x <;> simp_all [orderOf_zero, orderOf_one]',
               pre + 'intro x; fin_cases x <;> norm_num [orderOf_zero, orderOf_one]',
               pre + 'intro x hx; fin_cases x <;> simp_all [orderOf_zero, orderOf_one]',
               pre + 'intro x; fin_cases x <;> simp [orderOf_zero, orderOf_one]']
    blocks += tier2_run.gen_probe_block('cal-4pn', stmt4g, 'ZMod 2', {'p': '2'}, chains4)
    header = ['import Mathlib', 'open Polynomial', 'open scoped Quaternion', '']
    lines = list(header)
    for tag, lean in blocks:
        lines.append(f'-- TAG: {tag}')
        lines.append(lean)
        lines.append('')
    src = chr(10).join(lines)
    batch_path = os.path.join(ROOT, 'lean', 'tier2', 'cal_batch12.lean')
    open(batch_path, 'w', encoding='utf-8', newline=chr(10)).write(src)
    out, dt = tier2_run.compile_batch(batch_path)
    print(f'iter12 compile: {dt:.1f}s')
    open(os.path.join(ROOT, 'data/generalise_v4/calibration_iter12_errors.txt'), 'w', encoding='utf-8').write(out)
    results = tier2_run.parse_batch_results(out, [t for t, _ in blocks], src)
    for tag, res in sorted(results.items()):
        print(('HIT ' if res == 'hit' else 'fail'), tag)
    poss = [m for m in re.finditer(r'cal_batch12\.lean:(\d+):(\d+): error', out)]
    for i, m in enumerate(poss[:4]):
        endpos = poss[i+1].start() if i+1 < len(poss) else len(out)
        print(out[m.start():endpos][:190].replace(chr(10), ' // ')[:180])


if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'iter12':
    iter12()


def iter13():
    spec = json.load(open(os.path.join(ROOT, 'data/generalise_v4/calibration_spec.json'), encoding='utf-8'))
    rows = {r['id']: r for r in spec}
    blocks = []
    stmt4g = rows['cal-4-cauchy']['weakened_stmt'].replace('DivisionMonoid', 'GroupWithZero')
    stmt4g = stmt4g.replace('∃ x, orderOf', '∃ (x : G), orderOf')
    pre = 'haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; push_neg; '
    chains4 = [pre + 'intro x; fin_cases x <;> try rw [orderOf_zero] <;> try rw [orderOf_one] <;> norm_num',
               pre + 'intro x; fin_cases x <;> first | (rw [orderOf_zero]; norm_num) | (rw [orderOf_one]; norm_num)',
               pre + 'intro x; fin_cases x <;> rw [orderOf_zero, orderOf_one] <;> norm_num']
    blocks += tier2_run.gen_probe_block('cal-4tr', stmt4g, 'ZMod 2', {'p': '2'}, chains4)
    header = ['import Mathlib', 'open Polynomial', 'open scoped Quaternion', '']
    lines = list(header)
    for tag, lean in blocks:
        lines.append(f'-- TAG: {tag}')
        lines.append(lean)
        lines.append('')
    src = chr(10).join(lines)
    batch_path = os.path.join(ROOT, 'lean', 'tier2', 'cal_batch13.lean')
    open(batch_path, 'w', encoding='utf-8', newline=chr(10)).write(src)
    out, dt = tier2_run.compile_batch(batch_path)
    print(f'iter13 compile: {dt:.1f}s')
    open(os.path.join(ROOT, 'data/generalise_v4/calibration_iter13_errors.txt'), 'w', encoding='utf-8').write(out)
    results = tier2_run.parse_batch_results(out, [t for t, _ in blocks], src)
    for tag, res in sorted(results.items()):
        print(('HIT ' if res == 'hit' else 'fail'), tag)
    poss = [m for m in re.finditer(r'cal_batch13\.lean:(\d+):(\d+): error', out)]
    for i, m in enumerate(poss[:4]):
        endpos = poss[i+1].start() if i+1 < len(poss) else len(out)
        print(out[m.start():endpos][:200].replace(chr(10), ' // ')[:190])


if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'iter13':
    iter13()


def iter14():
    spec = json.load(open(os.path.join(ROOT, 'data/generalise_v4/calibration_spec.json'), encoding='utf-8'))
    rows = {r['id']: r for r in spec}
    blocks = []
    stmt4g = rows['cal-4-cauchy']['weakened_stmt'].replace('DivisionMonoid', 'GroupWithZero')
    stmt4g = stmt4g.replace('∃ x, orderOf', '∃ (x : G), orderOf')
    pre = 'haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; push_neg; intro x; fin_cases x'
    chains4 = [pre + ' <;> dsimp only <;> try rw [orderOf_zero] <;> try rw [orderOf_one] <;> norm_num',
               pre + ' <;> simp only [ZMod.natCast_self, Fin.zero_eta, Fin.mk_one] <;> try rw [orderOf_zero] <;> try rw [orderOf_one] <;> norm_num',
               pre + ' <;> change ¬orderOf 0 = 2; rw [orderOf_zero]; norm_num']
    blocks += tier2_run.gen_probe_block('cal-4ds', stmt4g, 'ZMod 2', {'p': '2'}, chains4)
    header = ['import Mathlib', 'open Polynomial', 'open scoped Quaternion', '']
    lines = list(header)
    for tag, lean in blocks:
        lines.append(f'-- TAG: {tag}')
        lines.append(lean)
        lines.append('')
    src = chr(10).join(lines)
    batch_path = os.path.join(ROOT, 'lean', 'tier2', 'cal_batch14.lean')
    open(batch_path, 'w', encoding='utf-8', newline=chr(10)).write(src)
    out, dt = tier2_run.compile_batch(batch_path)
    print(f'iter14 compile: {dt:.1f}s')
    open(os.path.join(ROOT, 'data/generalise_v4/calibration_iter14_errors.txt'), 'w', encoding='utf-8').write(out)
    results = tier2_run.parse_batch_results(out, [t for t, _ in blocks], src)
    for tag, res in sorted(results.items()):
        print(('HIT ' if res == 'hit' else 'fail'), tag)
    poss = [m for m in re.finditer(r'cal_batch14\.lean:(\d+):(\d+): error', out)]
    for i, m in enumerate(poss[:4]):
        endpos = poss[i+1].start() if i+1 < len(poss) else len(out)
        print(out[m.start():endpos][:190].replace(chr(10), ' // ')[:180])


if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'iter14':
    iter14()
