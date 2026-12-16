# Alignment review sample — fields / linear algebra v3 (Brief 8)

Reviewed by Claude Opus 5.5 (a different model from the one that made the alignments; not a human review). Note: this sample omits the Judson and mathlib statement texts that earlier samples showed; I checked claims against data/mathlib_fields1/nodes.full.jsonl and data/concepts_fields instead.

alignment-sha256: bc1f81ace90c1861e6fdf47af32e9c95f0315a9629295e0abe2ccb5cec56768c
seed: 20261216

40 alignments drawn by seeded random from the FINAL fields_v3 alignment,
stratified across labels, EXCLUDING the items of the first two fields samples.
Fill in the `verdict:` line with `ok`, `wrong`, or `unsure`.

## 1. `fields-example-sqrt2-sqrt3` — proposed: **none** (confidence 0.6)

lean_verified: not_applicable

Justification: worked example instantiating definitions; mathlib has no worked-example registry to align it to

verdict: ok
note: 

## 2. `degree-of-element` — proposed: **reformulated** (confidence 0.8)

mathlib `minpoly` (characterizes)

lean_verified: not_applicable

Justification: the degree of alpha over F is the natural degree of minpoly F alpha; not a separate definition in mathlib

verdict: ok
note: 

## 3. `transcendental-number` — proposed: **none** (confidence 0.8)

lean_verified: not_applicable

Justification: no transcendental-number object exists in the extraction scope

verdict: wrong
note: False absence claim: Transcendental (Mathlib/RingTheory/Algebraic/Defs.lean) is in the data as a boundary node; a transcendental number is Transcendental Q x. The same error was flagged in the fields v1 review (item 39).

## 4. `separable-extension` — proposed: **exact** (confidence 0.85)

mathlib `Algebra.IsSeparable` (defines)

lean_verified: not_applicable

Justification: Algebra.IsSeparable F E is exactly the all-elements-separable extension property

verdict: ok
note: 

## 5. `constructible-numbers-field` — proposed: **none** (confidence 0.85)

lean_verified: not_applicable

Justification: constructibility is not formalized in mathlib's field theory scope

verdict: ok
note: 

## 6. `transposition-and-p-cycle-generate` — proposed: **none** (confidence 0.75)

lean_verified: not_applicable

Justification: a transposition and a p-cycle generate S_p — combinatorial group generation fact; may exist in mathlib's permutation group theory but outside this extraction scope

verdict: wrong
note: False scope claim: Equiv.Perm.closure_prime_cycle_swap (Mathlib/GroupTheory/Perm/Closure.lean) is in the extracted data and is exactly this theorem.

## 7. `kernel-of-transformation` — proposed: **none** (confidence 0.75)

lean_verified: not_applicable

Justification: LinearMap.ker exists in mathlib but outside the bounded linear-algebra slice (LinearAlgebra.Basis/Dimension/Finrank/Span/...) — it is not even a boundary node in this extraction, so there is nothing in scope to align to

verdict: wrong
note: False claim that LinearMap.ker is 'not even a boundary node': it is one (Mathlib/Algebra/Module/Submodule/Ker.lean). This is the Brief 6 linear-transformation error again, and the absence-phrase check didn't catch it.

## 8. `fundamental-theorem-of-galois-theory` — proposed: **exact** (confidence 0.85)

mathlib `IntermediateField.fixingSubgroup_fixedField` (characterizes)

mathlib `IsGalois.fixedField_fixingSubgroup` (characterizes)

lean_verified: verified

Justification: THE correspondence: subfields biject with subgroups (fixingSubgroup_fixedField / fixedField_fixingSubgroup are the two inverse directions), order-reversing (the Galois insertion), degrees match indices, normality corresponds (InfiniteGalois.normal_iff_isGalois). mathlib has all pieces; no single pac

verdict: ok
note: Status says 'verified', not verified_full/partial: a vocabulary regression.

## 9. `vandermonde-matrix` — proposed: **none** (confidence 0.8)

lean_verified: not_applicable

Justification: the Vandermonde matrix lives in Mathlib.LinearAlgebra.Vandermonde / matrix theory outside the bounded slice; no in-scope realization

verdict: ok
note: Matrix.vandermonde isn't in the extracted data, so none is defensible.

## 10. `finite-theorem-6` — proposed: **none** (confidence 0.9)

lean_verified: not_applicable

Justification: BCH code equivalences — coding theory outside mathlib scope

verdict: ok
note: 

## 11. `finite-example-6-3-linear-code` — proposed: **none** (confidence 0.6)

lean_verified: not_applicable

Justification: worked example instantiating definitions; mathlib has no worked-example registry to align it to

verdict: ok
note: 

## 12. `fields-example-splitting` — proposed: **none** (confidence 0.6)

lean_verified: not_applicable

Justification: worked example instantiating definitions; mathlib has no worked-example registry to align it to

verdict: ok
note: 

## 13. `finite-example-gf-2-4` — proposed: **none** (confidence 0.6)

lean_verified: not_applicable

Justification: worked example instantiating definitions; mathlib has no worked-example registry to align it to

verdict: ok
note: 

## 14. `vect-example-subspace-poly` — proposed: **none** (confidence 0.6)

lean_verified: not_applicable

Justification: worked example instantiating definitions; mathlib has no worked-example registry to align it to

verdict: ok
note: 

## 15. `separable-polynomial` — proposed: **exact** (confidence 0.9)

mathlib `Polynomial.Separable` (defines)

lean_verified: not_applicable

Justification: Polynomial.Separable f is exactly separability — relatively prime to its derivative / distinct roots in a splitting field

verdict: ok
note: 

## 16. `field-automorphisms-form-group` — proposed: **exact** (confidence 0.85)

mathlib `RingAut.instGroup` (characterizes)

lean_verified: not_applicable

Justification: the automorphisms of a field form a group under composition — mathlib: ring automorphisms have a group instance RingAut.instGroup; the Galois-group-as-subgroup refinement is the fixingSubgroup machinery

verdict: ok
note: 

## 17. `simple-extension` — proposed: **reformulated** (confidence 0.8)

mathlib `IntermediateField.adjoin` (characterizes)

lean_verified: not_applicable

Justification: F(alpha) is IntermediateField.adjoin F {alpha} — mathlib has no separate 'simple extension' predicate; being generated by one element is a property of the adjoin construction

verdict: ok
note: 

## 18. `algebraic-number` — proposed: **reformulated** (confidence 0.75)

mathlib `Algebra.IsAlgebraic` (characterizes)

lean_verified: not_applicable

Justification: algebraic numbers are the elements algebraic over Q; mathlib has no dedicated algebraic-number type in scope (it is the algebraic closure of Q inside C as a typeclass instance)

verdict: wrong
note: Algebra.IsAlgebraic is the predicate on a whole extension. An algebraic number is an element with IsAlgebraic Q x (boundary node in the data). Same mix-up as fields v1 items 4 and 34.

## 19. `bch-code` — proposed: **none** (confidence 0.9)

lean_verified: not_applicable

Justification: coding theory is outside mathlib's algebra scope entirely; no realization

verdict: ok
note: 

## 20. `fixed-field-of-galois-group` — proposed: **exact** (confidence 0.9)

mathlib `IsGalois.fixedField_fixingSubgroup` (defines)

lean_verified: not_applicable

Justification: the fixed field of G(E/F) is exactly F for Galois extensions — IsGalois.fixedField_fixingSubgroup / InfiniteGalois.fixedField_fixingSubgroup

verdict: ok
note: 

## 21. `fields-lemma-lines-and-circles` — proposed: **none** (confidence 0.85)

lean_verified: not_applicable

Justification: intersections lie in quadratic extensions — geometric constructibility not in scope

verdict: ok
note: 

## 22. `vandermonde-determinant-formula` — proposed: **none** (confidence 0.8)

lean_verified: not_applicable

Justification: the Vandermonde determinant exists in mathlib's matrix theory but outside the bounded extraction scope

verdict: ok
note: As item 9.

## 23. `fields-lemma-3` — proposed: **none** (confidence 0.85)

lean_verified: not_applicable

Justification: lines/circles over F have coefficients in F — geometric constructibility not in scope

verdict: ok
note: 

## 24. `radical-extension-solvable-group` — proposed: **exact** (confidence 0.8)

mathlib `gal_X_pow_sub_C_isSolvable` (characterizes)

lean_verified: not_applicable

Justification: the Galois group of x^n - a is solvable — exactly gal_X_pow_sub_C_isSolvable (in scope in Mathlib/FieldTheory). mathlib states it without the characteristic-zero hypothesis; the Galois group of the polynomial is the automorphism group of its splitting field, matching G(E/F). The v1 absence claim was

verdict: ok
note: Judson's underlying lemma is the x^n - a case, so this matches.

## 25. `splitting-field-uniqueness` — proposed: **exact** (confidence 0.8)

mathlib `Polynomial.SplittingField.algEquivSplittingFieldAux` (characterizes)

lean_verified: verified

Justification: splitting fields unique up to isomorphism — mathlib's algEquiv machinery for splitting fields

verdict: wrong
note: Still realized by SplittingField.algEquivSplittingFieldAux, the internal implementation equivalence flagged in the Brief 6 review, and still 'verified'. Brief 7 A3 asked for this fix. Polynomial.IsSplittingField.algEquiv (in the data) is uniqueness up to isomorphism.

## 26. `fields-example-q-sqrt2` — proposed: **none** (confidence 0.6)

lean_verified: not_applicable

Justification: worked example instantiating definitions; mathlib has no worked-example registry to align it to

verdict: ok
note: 

## 27. `galois-proposition-4` — proposed: **reformulated** (confidence 0.75)

mathlib `AdjoinRoot.algEquivOfEq` (characterizes)

lean_verified: not_applicable

Justification: conjugate elements give isomorphic simple extensions — mathlib realizes this through the adjoin-root equivalences for roots of the same minimal polynomial; the conjugation-isomorphism as a packaged statement is scattered

verdict: wrong
note: AdjoinRoot.algEquivOfEq is an equivalence between AdjoinRoot of equal polynomials. This wrong lemma was flagged in the fields v1 review (item 33); minpoly.algEquiv is the match.

## 28. `vectors-and-scalars` — proposed: **none** (confidence 0.85)

lean_verified: not_applicable

Justification: terminology for the elements of a vector space and its field; there is no mathematical object to realize

verdict: ok
note: 

## 29. `minimal-polynomial` — proposed: **exact** (confidence 0.9)

mathlib `minpoly` (defines)

lean_verified: not_applicable

Justification: minpoly F alpha is exactly the monic polynomial of least degree with alpha as a root — mathlib proves unique, monic, irreducible as theorems about this definition

verdict: ok
note: 

## 30. `minimal-polynomial-existence` — proposed: **exact** (confidence 0.9)

mathlib `minpoly.monic` (characterizes)

mathlib `minpoly.irreducible` (characterizes)

lean_verified: verified

Justification: minpoly is monic (minpoly.monic), irreducible for integral elements (minpoly.irreducible), and divides any polynomial with alpha as root (minpoly.dvd) — all three of Judson's claims are theorems about the same definition

verdict: ok
note: 

## 31. `syndrome` — proposed: **none** (confidence 0.9)

lean_verified: not_applicable

Justification: coding theory is outside mathlib's algebra scope; no realization

verdict: ok
note: 

## 32. `vect-example-subspace-w` — proposed: **none** (confidence 0.6)

lean_verified: not_applicable

Justification: worked example instantiating definitions; mathlib has no worked-example registry to align it to

verdict: ok
note: 

## 33. `dual-space` — proposed: **exact** (confidence 0.8)

mathlib `Module.Dual` (defines)

lean_verified: not_applicable

Justification: the dual space V* = Hom(V, F) — exactly Module.Dual R M, the module of linear maps to the base ring (boundary node in Mathlib/LinearAlgebra/Dual/Defs.lean, validated per the Ernst v2 boundary convention). The v1 absence claim was false — the node exists as a boundary node.

verdict: ok
note: 

## 34. `vandermonde-determinant` — proposed: **none** (confidence 0.8)

lean_verified: not_applicable

Justification: as for the matrix — outside the extraction scope

verdict: ok
note: As item 9.

## 35. `vect-proposition-2` — proposed: **exact** (confidence 0.85)

mathlib `Submodule.span` (characterizes)

lean_verified: not_applicable

Justification: the span of a set of vectors is a subspace — mathlib's Submodule.span IS a submodule by construction (boundary node, the statement is the type of Submodule.span)

verdict: ok
note: 

## 36. `fields-example-cubert5-sqrt5-i` — proposed: **none** (confidence 0.6)

lean_verified: not_applicable

Justification: worked example instantiating definitions; mathlib has no worked-example registry to align it to

verdict: ok
note: 

## 37. `galois-group` — proposed: **reformulated** (confidence 0.85)

mathlib `IntermediateField.fixingSubgroup` (characterizes)

lean_verified: not_applicable

Justification: G(E/F) in mathlib is Gal(E/F) = the type of F-algebra automorphisms of E (E ~=a[F] E); the Galois group as an object exists but the primary vocabulary is the fixingSubgroup/automorphism-group-as-type — the notation-ized group is a type, not a subgroup of a larger ambient

verdict: wrong
note: IntermediateField.fixingSubgroup is a subgroup construction, not the Galois group. The Galois group is Gal(E/F), i.e. AlgEquiv (in the data as a boundary node).

## 38. `vect-proposition-1` — proposed: **reformulated** (confidence 0.8)

mathlib `zero_smul` (characterizes)

mathlib `smul_zero` (characterizes)

lean_verified: not_applicable

Justification: scalar arithmetic identities in a vector space (0v = 0, a0 = 0, (-a)v = -(av)); mathlib proves these as smul_zero, zero_smul, neg_smul for any module — same content, but they are individual simp lemmas rather than a packaged proposition

verdict: ok
note: 

## 39. `simple-extension-basis` — proposed: **exact** (confidence 0.85)

mathlib `AdjoinRoot.powerBasis` (characterizes)

lean_verified: not_applicable

Justification: 1, alpha, ..., alpha^(n-1) is a basis of the simple extension — exactly AdjoinRoot.powerBasis and the powerBasis machinery; uniqueness of expression is the basis property

verdict: ok
note: 

## 40. `splitting-field-isomorphism-extension` — proposed: **exact** (confidence 0.8)

mathlib `Polynomial.IsSplittingField.adjoin_rootSet` (characterizes)

lean_verified: not_applicable

Justification: isomorphisms extend to splitting fields — the splitting field uniqueness machinery in mathlib (IsSplittingField algebra equivalences)

verdict: wrong
note: IsSplittingField.adjoin_rootSet says a splitting field is generated by the roots, which isn't isomorphism extension. Polynomial.IsSplittingField.lift and Polynomial.SplittingField.lift (in the data) extend maps to splitting fields.
