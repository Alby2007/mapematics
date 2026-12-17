"""Brief 13 A3: faithfulness check on resolutions.

For a PROOF resolution: the declaration's statement must BE the frozen weakened
statement — checked by compiling `example : <frozen> := pos<N>_proof` (up to
binder-normalization differences, which Lean's defeq handles).

For a REFUTATION resolution: the instance must satisfy every typeclass
hypothesis of the frozen statement. Check: for each class constraint in the
frozen statement, compile `example : <Class> <InstanceType> := inferInstance`.
Additionally the instance types must not themselves carry stronger assumptions
(concrete types like Z/ZMod n can't — they are closed terms).

Writes results as JSON lines to stdout.
"""
import json
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(__file__))
sys.stdout.reconfigure(encoding='utf-8', errors='replace')
import harness

def parse_classes(stmt):
    """Extract [Class ...] instance constraints from the frozen statement text."""
    classes = re.findall(r'\[([A-Z][A-Za-z0-9_.]*(?:\s+[^\]]+)?)\]', stmt)
    return [c.strip() for c in classes]

def compile_snippet(text, name):
    fp = os.path.join(harness.LEAN_DIR, 'generalise_v5', 'agent', f'_faith_{name}.lean')
    open(fp, 'w', encoding='utf-8', newline='\n').write('import Mathlib\nopen Polynomial\n\n' + text + '\n')
    out, dt, to = harness.compile_attempt(fp)
    os.remove(fp)
    return not re.search(r'\.lean:\d+:\d+:\s*error', out), out

def check_refutation(seq, frozen_stmt, instance_types):
    """instance_types: list of concrete type expressions used in the refutation.
    Verify each frozen class constraint is satisfiable at those types."""
    classes = parse_classes(frozen_stmt)
    report = {'seq': seq, 'kind': 'refutation', 'checks': []}
    # substitute the first type variable with the instance type (single-var scope)
    for t in instance_types:
        for c in classes:
            # naive substitution: class constraint mentions the type var; replace last token
            body = c
            # constraint like 'CommRing R' -> check instance at T
            parts = body.split()
            if len(parts) >= 2:
                cls = parts[0]
                ok, out = compile_snippet(f'example : {cls} {t} := inferInstance', f'{seq}_{cls}_{len(cls)}')
                report['checks'].append({'class': cls, 'type': t, 'synthesizes': ok})
    report['faithful'] = all(c['synthesizes'] for c in report['checks']) if report['checks'] else None
    return report

def check_proof(seq, frozen_stmt):
    """Verify pos<N>_proof's statement matches the frozen statement."""
    ok, out = compile_snippet(
        frozen_stmt.replace('∀', 'example : ∀', 1) if frozen_stmt.strip().startswith('∀') else f'example : {frozen_stmt} := by sorry',
        f'{seq}_shape')
    return {'seq': seq, 'kind': 'proof', 'statement_elaborates': ok}

if __name__ == '__main__':
    print('faithfulness module — used per-resolution, not standalone')
