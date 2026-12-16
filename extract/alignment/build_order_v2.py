"""Build order alignment v2 (Brief 10 A3): corrects the reviewer-flagged rows
with protocol-verified realizations. v1 is frozen; this writes alignment_v2.jsonl.
"""
import json
import sys

sys.stdout.reconfigure(encoding='utf-8', errors='replace')

SRC = 'data/alignment/order/alignment.jsonl'
DST = 'data/alignment/order/alignment_v2.jsonl'


def mk(node_id, role='primary'):
    return {'node_id': node_id, 'role': role, 'seed': False}


CORRECTIONS = {
    'term-boolean-supremum': {
        'label': 'reformulated',
        'mathlib_realizations': [mk('IsLUB')],
        'justification': ('Corrected in v2 (A3-005): Judson supremum is the least upper bound itself, '
                          'faithfully IsLUB; sSup exists only in complete lattices and was the wrong '
                          'realization for a general-lattice concept.'),
    },
    'term-boolean-infimum': {
        'label': 'reformulated',
        'mathlib_realizations': [mk('IsGLB')],
        'justification': ('Corrected in v2 (A3-005): dual of supremum; IsGLB is the faithful realization, '
                          'sInf exists only in complete lattices.'),
    },
    'boolean-theorem-partial-order': {
        'label': 'exact',
        'mathlib_realizations': [mk("Lattice.mk'")],
        'justification': ("Corrected in v2 (A3-004): Judson T3 (commutative idempotent operations with "
                          "absorption yield a lattice via a <= b iff a v b = b) is exactly the constructor "
                          "Lattice.mk' (Order/Lattice.lean:206)."),
        'confidence': 0.9,
    },
    'boolean-lemma-zero-vee': {
        'label': 'exact',
        'mathlib_realizations': [mk('IsAtom.inf_eq_bot_of_ne')],
        'justification': ('Corrected in v2 (A3-003): Judson L2 (distinct atoms meet to zero) is exactly '
                          'IsAtom.inf_eq_bot_of_ne (Order/Atoms.lean:235), in the project extraction.'),
        'confidence': 0.9,
    },
    'boolean-theorem-classification-boolean-algebra': {
        'label': 'more_general',
        'mathlib_realizations': [mk('CompleteAtomicBooleanAlgebra.toSetOfIsAtom'),
                                 mk('Fintype.toCompleteAtomicBooleanAlgebra', role='supporting')],
        'justification': ('Corrected in v2 (A3-001): the v1 claim of absence was false. '
                          'CompleteAtomicBooleanAlgebra.toSetOfIsAtom (Order/Atoms.lean:584) is the '
                          'order-iso onto the power set of atoms, strictly more general (no finiteness '
                          'needed); the finite case follows via Fintype.toCompleteAtomicBooleanAlgebra '
                          '(Data/Fintype/Order.lean:137). Both pinned; the first is in the project extraction.'),
        'confidence': 0.9,
    },
    'judson-boolean-corollary-1': {
        'label': 'reformulated',
        'mathlib_realizations': [mk('Fintype.card_set', role='supporting')],
        'justification': ('Corrected in v2 (A3-002): not absent; follows from the classification iso '
                          'composed with Fintype.card_set. No standalone corollary, hence reformulated '
                          'rather than exact.'),
        'confidence': 0.75,
    },
    'lemma-atoms': {
        'label': 'reformulated',
        'mathlib_realizations': [mk('CompleteAtomicBooleanAlgebra.toSetOfIsAtom', role='supporting')],
        'justification': ('A3-006 (substantiated as stated, narrowly): no single scoped lemma of the form '
                          'x = sup of atoms below x, but the decomposition exists through the '
                          'toSetOfIsAtom iso machinery; reformulated is the honest label.'),
    },
}

rows = [json.loads(l) for l in open(SRC, encoding='utf-8')]
out = []
changed = 0
for r in rows:
    cid = r['judson_concept_id']
    if cid in CORRECTIONS:
        c = CORRECTIONS[cid]
        r2 = dict(r)
        r2.update(c)
        r2['v2_correction'] = True
        out.append(r2)
        changed += 1
    else:
        out.append(r)
with open(DST, 'w', encoding='utf-8', newline='\n') as f:
    for r in out:
        f.write(json.dumps(r, ensure_ascii=False) + '\n')
print(f'v2 written: {len(out)} rows, {changed} corrected')
