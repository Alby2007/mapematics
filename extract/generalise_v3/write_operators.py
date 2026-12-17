"""Brief 11 B1: operators v3 (freeze 1). Brief 10 operators kept with:
- A1: rw-roots-to-evalset v3 — root set cardinality in Set.encard (infinite -> top,
  non-degenerate), alternatively finiteness + ncard. ncard-only form forbidden.
- A2: degeneracy guard v2 — the full collapsing-cardinality list.
- B1: witness library frozen alongside.
"""
import json

OPS = []

# --- typeclass operators kept from v2 (unchanged semantics) ---
for op in json.loads(open('data/generalise_v2/operators.jsonl', encoding='utf-8').read().strip().split('\n')[0]), :
    pass  # placeholder — real copy below

def load_v2():
    return [json.loads(l) for l in open('data/generalise_v2/operators.jsonl', encoding='utf-8')]

v3 = []
for o in load_v2():
    o = dict(o)
    if o['id'] == 'rw-roots-to-evalset':
        # A1: replace with the v3 form
        o['id'] = 'rw-roots-to-evalset-v3'
        o['version'] = 3
        o['with_expr'] = ('the root set {x | p.eval x = 0} with Set.encard (infinite maps to top, '
                          'so the bound fails rather than holding vacuously), or the form '
                          '"the root set is finite AND its Set.ncard is at most the degree"')
        o['faithfulness'] = ('over a commutative domain the root set of a nonzero p is finite and '
                             'its cardinality counting multiplicities is the roots multiset card; '
                             'encard agrees with ncard on finite sets, so the v3 form is identical '
                             'to the classical statement over domains and non-degenerate elsewhere: '
                             'an infinite root set maps to top and violates the bound instead of '
                             'collapsing to 0. The finiteness+ncard variant states the finiteness '
                             'explicitly as a hypothesis. Set.ncard alone is FORBIDDEN in this '
                             'operator because ncard(infinite) = 0 makes bounds vacuous.')
        o['supersedes'] = 'rw-roots-to-evalset (v2, degenerate: ncard(infinite)=0)'
    v3.append(o)

# degeneracy guard v2 as a machine-checkable list attached to every finite-drop operator
DEGENERATE_CARDINALITIES = [
    'Nat.card', 'Fintype.card', 'Set.ncard', 'Finset.card', 'orderOf', 'Set.encard_strict_notes'
]
GUARD_V2 = {
    'id': 'degeneracy-guard-v2',
    'kind': 'guard',
    'cardinalities_that_collapse': [
        {'name': 'Nat.card', 'collapse': 'infinite type -> 0'},
        {'name': 'Fintype.card', 'collapse': 'requires Fintype instance; meaningless after finiteness drop'},
        {'name': 'Set.ncard', 'collapse': 'infinite set -> 0'},
        {'name': 'Finset.card_of_coerced_set', 'collapse': 'coercion of infinite set -> empty finset -> 0'},
        {'name': 'orderOf', 'collapse': 'infinite order -> 0'},
    ],
    'rule': ('a candidate whose weakened statement mentions any of these after a finiteness-altering '
             'operator is tagged card_degenerate_risk; a proof of such a candidate must state why it '
             'does not rely on the collapse or the outcome is degenerate, not generalisation_proved'),
}
v3.append(GUARD_V2)

with open('data/generalise_v3/operators.jsonl', 'w', encoding='utf-8', newline='\n') as f:
    for o in v3:
        f.write(json.dumps(o, ensure_ascii=False) + '\n')
print('operators v3 written:', len(v3))

# --- witness library (frozen with operators) ---
WITNESSES = [
    # weakened-to class -> witness structures with instance info for typechecking
    {'target_class': 'Monoid', 'witnesses': [
        {'name': 'ZMod 2 multiplicative monoid', 'type': 'ZMod 2', 'instances': 'Monoid (comm), finite', 'decide': True},
        {'name': 'ZMod 3 multiplicative monoid', 'type': 'ZMod 3', 'instances': 'Monoid (comm), finite', 'decide': True},
        {'name': 'ZMod 4 multiplicative monoid', 'type': 'ZMod 4', 'instances': 'Monoid (comm), finite, has non-invertible nonzero', 'decide': True},
        {'name': 'ZMod 6 multiplicative monoid', 'type': 'ZMod 6', 'instances': 'Monoid (comm), finite, zero divisors', 'decide': True},
        {'name': 'ZMod 8 multiplicative monoid', 'type': 'ZMod 8', 'instances': 'Monoid (comm), finite, zero divisors', 'decide': True},
        {'name': 'Multiplicative Nat', 'type': 'Multiplicative Nat', 'instances': 'Monoid (comm), infinite, cancellative', 'decide': False},
    ]},
    {'target_class': 'DivisionMonoid', 'witnesses': [
        {'name': 'ZMod 2 as group-with-zero', 'type': 'ZMod 2', 'instances': 'GroupWithZero, finite', 'decide': True,
         'note': 'the reviewer position-10 witness: card 2, no element of multiplicative order 2'},
        {'name': 'ZMod 3 as group-with-zero', 'type': 'ZMod 3', 'instances': 'GroupWithZero, finite', 'decide': True},
    ]},
    {'target_class': 'Group', 'witnesses': [
        {'name': 'S3', 'type': 'Equiv.Perm (Fin 3)', 'instances': 'Group, finite, noncommutative', 'decide': True},
    ]},
    {'target_class': 'Ring', 'witnesses': [
        {'name': 'M2(ZMod 2)', 'type': 'Matrix (Fin 2) (Fin 2) (ZMod 2)', 'instances': 'Ring, finite, noncommutative', 'decide': True},
        {'name': 'upper-triangular 2x2 over ZMod 2', 'type': 'subtype of Matrix (Fin 2) (Fin 2) (ZMod 2)', 'instances': 'Ring, finite, noncommutative, solvable', 'decide': True,
         'note': 'carried as a matrix subtype; harness may substitute M2 if subtype instantiation fails'},
        {'name': 'Quaternion Q', 'type': 'Quaternion Q', 'lean_type': 'QuaternionRat', 'instances': 'Ring, noncommutative, division', 'decide': False},
    ]},
    {'target_class': 'DivisionRing', 'witnesses': [
        {'name': 'Quaternion Q', 'type': 'Quaternion Q', 'instances': 'DivisionRing, noncommutative', 'decide': False,
         'note': 'no finite noncommutative division rings exist (Wedderburn)'},
    ]},
    {'target_class': 'NoZeroDivisors', 'witnesses': [
        {'name': 'trivial ring', 'type': 'PUnit', 'instances': 'CommRing, Subsingleton, NoZeroDivisors (scoped instance)', 'decide': True},
        {'name': 'Nat union infinity semiring', 'type': 'ENat or WithTop Nat', 'instances': 'commutative semiring, no zero divisors, NOT cancellative', 'decide': False,
         'note': 'the reviewer example: infinity * 1 = infinity * 2'},
    ]},
    {'target_class': 'Finite dropped', 'witnesses': [
        {'name': 'Multiplicative Z', 'type': 'Multiplicative Int', 'instances': 'Group (comm), infinite', 'decide': False},
        {'name': 'Multiplicative Nat', 'type': 'Multiplicative Nat', 'instances': 'Monoid (comm), infinite', 'decide': False},
        {'name': 'Q', 'type': 'Rat', 'instances': 'Field, infinite', 'decide': False},
    ]},
]
with open('data/generalise_v3/witnesses.jsonl', 'w', encoding='utf-8', newline='\n') as f:
    for w in WITNESSES:
        f.write(json.dumps(w, ensure_ascii=False) + '\n')
print('witness library written:', sum(len(w['witnesses']) for w in WITNESSES), 'witnesses in', len(WITNESSES), 'classes')
