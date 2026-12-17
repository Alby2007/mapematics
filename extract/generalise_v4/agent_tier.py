"""Brief 12 D2: agent tier harness — enforced windows, harness-written labels.

Design (frozen before the agent freeze):
- two operator-matched arms of 15 (guided / unguided) drawn from census
  `unresolved` candidates, seeded interleaved order;
- the harness writes start/end records with timestamps;
- a window stays open a full 8 minutes unless the candidate resolves earlier
  (resolution = a compiled proof or a compiled refutation, verified by the
  harness compiling the agent's Lean file);
- the agent MUST write a Lean file for every attempt (a proof attempt or a
  counterexample attempt that elaborates up to `sorry`);
- the harness labels an attempt `cursory` when there is no Lean file, or the
  window ends with fewer than three distinct strategies in the log — the
  agent never labels itself.
"""
import datetime
import hashlib
import json
import os
import random
import sys
import time

sys.stdout.reconfigure(encoding='utf-8', errors='replace')
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
DATA = os.path.join(ROOT, 'data', 'generalise_v4')

WINDOW_S = 8 * 60


def select_arms(seed=20261217):
    """Operator-matched arms of 15 guided + 15 unguided from census unresolved."""
    roll = json.load(open(os.path.join(DATA, 'census_rollup.json'), encoding='utf-8'))
    pool = [json.loads(l) for l in open(os.path.join(DATA, 'census_pool.jsonl'), encoding='utf-8')]
    unresolved = [p for p in pool
                  if not roll[p['gate_id']]['tier1_hit'] and not roll[p['gate_id']]['tier2_hits']
                  and not p.get('cosmetic_risk')]
    guided = [p for p in unresolved if p['evidence'] == 'map']
    unguided = [p for p in unresolved if p['evidence'] != 'map']
    random.seed(seed)
    random.shuffle(guided)
    random.shuffle(unguided)
    # operator-matching: pair by operator, interleaved seeded order
    arms = []
    op_count = {}
    for p in guided:
        op_count.setdefault(p['operator'], {'g': [], 'u': []})
        op_count[p['operator']]['g'].append(p)
    for p in unguided:
        op_count.setdefault(p['operator'], {'g': [], 'u': []})
        op_count[p['operator']]['u'].append(p)
    gsel, usel = [], []
    for op, d in sorted(op_count.items(), key=lambda kv: -len(kv[1]['g']) - len(kv[1]['u'])):
        n = min(len(d['g']), len(d['u']))
        gsel += d['g'][:n]
        usel += d['u'][:n]
    gsel, usel = gsel[:15], usel[:15]
    # interleave deterministically
    order = []
    rng = random.Random(seed)
    combined = [('guided', p) for p in gsel] + [('unguided', p) for p in usel]
    rng.shuffle(combined)
    return combined


def freeze_arms():
    arms = select_arms()
    out = os.path.join(DATA, 'agent_arms.jsonl')
    with open(out, 'w', encoding='utf-8', newline='\n') as f:
        for i, (arm, p) in enumerate(arms):
            f.write(json.dumps({'seq': i, 'arm': arm, 'gate_id': p['gate_id'], 'source': p['source'],
                                'operator': p['operator'], 'weakened_stmt': p['weakened_stmt'],
                                'module': p['module'], 'group': p['group']}, ensure_ascii=False) + '\n')
    h = hashlib.sha256(open(out, 'rb').read()).hexdigest()
    print(f'arms frozen: {len(arms)} positions ({sum(1 for a, _ in arms if a == "guided")} guided) hash {h[:12]}')
    return arms


class Window:
    """The harness-side window state for one agent-tier position."""

    def __init__(self, seq, gate_id):
        self.seq = seq
        self.gate_id = gate_id
        self.log_path = os.path.join(DATA, 'agent_log.jsonl')

    def _write(self, rec):
        with open(self.log_path, 'a', encoding='utf-8', newline='\n') as f:
            f.write(json.dumps(rec, ensure_ascii=False) + '\n')

    def start(self):
        self.t0 = time.time()
        self._write({'seq': self.seq, 'gate_id': self.gate_id, 'event': 'start',
                     'ts': datetime.datetime.now(datetime.timezone.utc).isoformat()})

    def close(self, resolved, lean_file, strategies):
        dt = time.time() - self.t0
        cursory = (not lean_file) or len(strategies) < 3
        underrun = dt < WINDOW_S and not resolved
        self._write({'seq': self.seq, 'gate_id': self.gate_id, 'event': 'end',
                     'ts': datetime.datetime.now(datetime.timezone.utc).isoformat(),
                     'window_s': round(dt, 1), 'resolved': resolved,
                     'lean_file': lean_file, 'n_strategies': len(strategies),
                     'cursory': cursory, 'underrun_unresolved': underrun})
        return {'cursory': cursory, 'underrun': underrun, 'window_s': dt}


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'freeze':
        freeze_arms()
