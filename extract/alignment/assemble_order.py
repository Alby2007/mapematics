"""Author the order-theory alignment (Judson boolean.xml chapter -> mathlib order scope).

Judgements authored from the chapter reading plus scoped mathlib searches,
following the regression-file discipline (verify lemma content, no internal
implementations, honest scope absences).
"""
import json
import os


def R(node_id, role='defines'):
    return {'node_id': node_id, 'role': role, 'seed': False, 'source': 'mathlib'}


ROWS = [
 ('term-boolean-relation', 'reformulated', [],
  'A binary relation in mathlib is `Rel a a : a -> a -> Prop` — the curried function type, with no single typeclass realization in the order scope. Boundary-level concept.', 0.6),
 ('term-boolean-partial-order', 'exact', [R('PartialOrder')],
  'Judson: reflexive, antisymmetric, transitive relation. mathlib PartialOrder bundles exactly these (extends Preorder with antisymmetry).', 0.95),
 ('term-boolean-reflexive', 'reformulated', [],
  'Reflexivity in mathlib lives as refl lemmas per relation and in typeclasses outside the extracted scope; no standalone scoped node.', 0.6),
 ('term-boolean-antisymmetric', 'reformulated', [],
  'Antisymmetry is a field of PartialOrder (le_antisymm), not a standalone scoped declaration.', 0.6),
 ('term-boolean-transitive', 'reformulated', [],
  'Transitivity is le_trans, a field of Preorder. No standalone scoped realization.', 0.6),
 ('term-boolean-partially-ordered-set', 'exact', [R('PartialOrder')],
  'Synonym of partial order — same realization.', 0.9),
 ('term-boolean-poset', 'exact', [R('PartialOrder')],
  'Synonym — same realization.', 0.9),
 ('term-boolean-power-set', 'reformulated', [],
  'Power set in mathlib is Set a itself; Set.powerset is outside the order scope. No single in-scope power-set constructor.', 0.55),
 ('term-boolean-upper-bound', 'exact', [R('upperBounds')],
  'Judson: b is an upper bound for A if a <= b for all a in A. mathlib upperBounds s is exactly the set of such elements.', 0.95),
 ('term-boolean-least-upper-bound', 'exact', [R('IsLUB')],
  'Judson: an upper bound below every upper bound. IsLUB s a is exactly this.', 0.95),
 ('term-boolean-supremum', 'exact', [R('sSup')],
  'The supremum operation — mathlib sSup. Judson uses supremum for the lub itself; same notion, operationalized.', 0.9),
 ('term-boolean-lower-bound', 'exact', [R('lowerBounds')],
  'Dual of upper bound.', 0.95),
 ('term-boolean-greatest-lower-bound', 'exact', [R('IsGLB')],
  'Dual.', 0.95),
 ('term-boolean-infimum', 'exact', [R('sInf')],
  'Dual of sSup.', 0.9),
 ('judson-boolean-theorem-1', 'exact', [R('IsLUB.unique')],
  'Judson T1: the least upper bound of a subset, if it exists, is unique. IsLUB.unique : IsLUB s a -> IsLUB s b -> a = b is exactly this.', 0.95),
 ('term-boolean-lattice', 'exact', [R('Lattice')],
  'Judson: poset in which every pair has a lub and a glb. mathlib Lattice is the same content packaged as a typeclass with binary sup/inf.', 0.9),
 ('term-boolean-join', 'exact', [R('SemilatticeSup')],
  'Join a v b is the binary supremum; mathlib SemilatticeSup axiomatizes exactly a join-semilattice.', 0.9),
 ('term-boolean-meet', 'exact', [R('SemilatticeInf')],
  'Dual — meet; SemilatticeInf.', 0.9),
 ('judson-boolean-theorem-2', 'exact', [R('sup_comm', 'related'), R('sup_assoc', 'related'), R('sup_idem', 'related'), R('inf_sup_self', 'related')],
  'Judson T2: lattice laws — commutativity, associativity, idempotence, absorption. All are theorems of mathlib lattices: sup_comm/inf_comm, sup_assoc/inf_assoc, sup_idem/inf_idem, inf_sup_self/sup_inf_self.', 0.9),
 ('boolean-theorem-partial-order', 'reformulated', [R('SemilatticeSup', 'related')],
  'Judson T3: a set with commutative idempotent operations satisfying absorption becomes a lattice via a <= b iff a v b = b. mathlib builds it the other way: SemilatticeSup DEFINES le as sup_eq — the same construction, but the converse direction is not a single theorem.', 0.8),
 ('term-boolean-largest-element', 'exact', [R('IsGreatest'), R('OrderTop', 'related')],
  'Largest element: IsGreatest; as a typeclass on the whole order it is OrderTop.', 0.85),
 ('term-boolean-smallest-element', 'exact', [R('IsLeast'), R('OrderBot', 'related')],
  'Dual.', 0.85),
 ('term-boolean-complemented', 'exact', [R('ComplementedLattice')],
  'Judson: lattice with 0,1 in which every x has y with x v y = 1 and x ^ y = 0. mathlib ComplementedLattice is exactly existence of complements.', 0.9),
 ('term-boolean-distributive', 'exact', [R('DistribLattice')],
  'Distributive lattice — exact match.', 0.95),
 ('boolean-theorem-distributive-lattice', 'reformulated', [],
  'Judson T4: the two distributive laws are equivalent in any lattice. In mathlib DistribLattice assumes one direction and derives the other inside the class construction; no standalone iff theorem in scope.', 0.75),
 ('term-boolean-boolean-algebra', 'exact', [R('BooleanAlgebra')],
  'Complemented distributive lattice — exact match.', 0.95),
 ('judson-boolean-theorem-5', 'reformulated', [],
  'Judson T5: equivalent axiomatizations of Boolean algebras. mathlib fixes one axiomatization; no comparison theorem.', 0.7),
 ('judson-boolean-theorem-6', 'exact', [R('compl_sup', 'related'), R('compl_inf', 'related'), R('compl_compl', 'related')],
  'Judson T6: De Morgan laws and involution — compl_sup/compl_inf (De Morgan), compl_compl (involution).', 0.9),
 ('term-boolean-finite-boolean-algebra', 'reformulated', [],
  'Composition BooleanAlgebra + Finite — no single node; standard hypothesis combination.', 0.7),
 ('term-boolean-isomorphism', 'exact', [R('OrderIso')],
  'Order-preserving bijection with order-preserving inverse — OrderIso is exactly the bundled order isomorphism.', 0.9),
 ('term-boolean-atom', 'exact', [R('IsAtom')],
  'Judson: a nonzero element with nothing strictly between 0 and it. mathlib IsAtom a : a ne bot and forall b, b < a -> b = bot — exactly this.', 0.9),
 ('judson-boolean-lemma-1', 'reformulated', [R('IsAtomic.exists_atom', 'related'), R('Finite.to_isAtomic', 'related')],
  'Judson L1: in a finite Boolean algebra every nonzero b has an atom below it. mathlib: IsAtomic.eq_bot_or_exists_atom_le is the general statement; Finite.to_isAtomic gives atomicity of finite orders. Composition matches but no single finite-BA lemma.', 0.85),
 ('boolean-lemma-zero-vee', 'reformulated', [],
  'Judson L2: distinct atoms meet to zero. In mathlib this follows from IsAtom disjointness properties; no standalone two-atom lemma in scope.', 0.7),
 ('boolean-lemma-partial-order-equivalence', 'reformulated', [],
  'Judson L3: x <= y iff x ^ y = x iff x v y = y. These are general lattice facts inf_eq_left/sup_eq_right — present but as lattice lemmas, not Boolean-specific.', 0.75),
 ('judson-boolean-lemma-4', 'exact', [R('BooleanAlgebra.le_iff_atom_le_imp')],
  'Judson L4: x <= y iff every atom below x is below y. mathlib BooleanAlgebra.le_iff_atom_le_imp is exactly this.', 0.9),
 ('lemma-atoms', 'reformulated', [R('BooleanAlgebra.eq_iff_atom_le_iff', 'related')],
  'Judson L5: every element of a finite Boolean algebra is the join of the atoms below it. mathlib has eq_iff_atom_le_iff and CompleteAtomicBooleanAlgebra decomposition machinery, but the finite join-of-atoms statement is not a single scoped lemma.', 0.8),
 ('boolean-theorem-classification-boolean-algebra', 'partial', [],
  'Judson T7: every finite Boolean algebra is isomorphic to the power set of its atoms. No such classification theorem found in the extracted scope — IsAtom, OrderIso and powerset exist but the classification itself appears ABSENT. A genuine gap candidate.', 0.8),
 ('judson-boolean-corollary-1', 'partial', [],
  'Corollary: a finite Boolean algebra has cardinality 2^n. Depends on the absent classification — also absent.', 0.8),
 ('term-boolean-switch', 'none', [], 'Applied circuit content — no mathematical realization in mathlib.', 0.95),
 ('term-boolean-open', 'none', [], 'Circuit terminology — not mathematics in scope.', 0.95),
 ('term-boolean-closed', 'none', [], 'Circuit terminology.', 0.95),
 ('term-boolean-series', 'none', [], 'Circuit terminology.', 0.95),
 ('term-boolean-parallel', 'none', [], 'Circuit terminology.', 0.95),
 ('term-boolean-series-parallel-circuits', 'none', [], 'Circuit terminology.', 0.95),
 ('boolean-theorem-circuit', 'none', [], 'Judson T8: circuit equivalence classes as switching functions — applied content outside mathlib scope.', 0.9),
 ('term-boolean-totally-ordered-set', 'exact', [R('LinearOrder')],
  'Totally ordered set — mathlib LinearOrder.', 0.95),
 ('term-boolean-order-preserving', 'exact', [R('Monotone')],
  'Order-preserving map — Monotone f.', 0.9),
 ('term-boolean-lattice-homomorphism', 'exact', [R('LatticeHom')],
  'Lattice homomorphism — LatticeHom.', 0.9),
 ('term-boolean-boolean', 'none', [], 'Bare adjective — no independent mathematical content to realize.', 0.9),
 ('term-boolean-switching-function-on-n-variables', 'reformulated', [],
  'A switching function is a Boolean function Bool^n -> Bool — exists as a type but not as a named concept in scope.', 0.65),
]


def main():
    assert len(ROWS) == 50, len(ROWS)
    os.makedirs('data/alignment/order', exist_ok=True)
    with open('data/alignment/order/alignment.jsonl', 'w', encoding='utf-8', newline='\n') as f:
        for cid, label, reals, just, conf in ROWS:
            f.write(json.dumps({
                'judson_concept_id': cid,
                'label': label,
                'mathlib_realizations': reals,
                'confidence': conf,
                'justification': just,
                'lean_verified': 'not_applicable',
                'typeclass_general': False,
            }, ensure_ascii=False) + '\n')
    from collections import Counter
    print('order alignment written:', len(ROWS), Counter(r[1] for r in ROWS))


if __name__ == '__main__':
    main()
