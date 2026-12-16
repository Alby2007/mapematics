"""Hand-authored mathlib alignment table for field-theory/linear-algebra
definition concepts (Brief 6 Part B).

Schema per entry: concept_id -> (label, confidence, [(mathlib-node, role), ...],
justification, [convention_mismatches]). Same as ring_results_table.py.

Convention notes applying across the table (recorded in decisions.md):
- mathlib models field extensions as an algebra map Algebra F E (injective
  homomorphism) with IntermediateField F E for subextensions; Judson models
  them as subfield inclusions F subset E. Rows affected carry the
  'extension-as-algebra' mismatch tag.
- mathlib's vector spaces are modules over a field; there is no separate
  VectorSpace structure (the typeclass-general realization is Module).
- Judson's algebra is unital throughout; mathlib's ring/typeclass hierarchy
  is more general. Where the realization strictly generalizes, the row is
  marked typeclass_general in the assembler, not here.
"""

# label vocabulary: exact | reformulated | partial | more_general | more_specific | none

DEFS = {
    # ---------------- linear algebra ----------------
    "vector-space": (
        "more_general", 0.9,
        [("Module", "characterizes")],
        "a vector space over F is exactly a module over the field F; mathlib has no separate VectorSpace structure — Module over a division ring/field is the realization, strictly more general (any semiring of scalars)",
    ),
    "vectors-and-scalars": (
        "none", 0.85,
        [],
        "terminology for the elements of a vector space and its field; there is no mathematical object to realize",
    ),
    "subspace": (
        "more_general", 0.9,
        [("Submodule", "characterizes")],
        "a subspace of a vector space is a submodule; mathlib's Submodule covers modules over any semiring (boundary node in the bounded slice — the structure itself lives outside the extracted prefixes)",
    ),
    "linear-combination": (
        "reformulated", 0.8,
        [("Finsupp.linearCombination", "characterizes")],
        "mathlib reformulates linear combinations as finitely-supported coefficient functions with Finsupp.linearCombination; the finite-sum form is a theorem about it, not the definition",
    ),
    "spanning-set": (
        "reformulated", 0.85,
        [("Submodule.span", "defines")],
        "mathlib's primitive is the span operator (smallest submodule containing the set); 'S spans V' is the proposition Submodule.span R s = top, not a defined term",
    ),
    "linearly-independent": (
        "more_general", 0.9,
        [("LinearIndependent", "defines")],
        "LinearIndependent R v is exactly independence of the family v, for modules over any semiring — strictly more general than Judson's field-scoped definition",
    ),
    "linearly-dependent": (
        "reformulated", 0.8,
        [("LinearIndependent", "characterizes")],
        "mathlib has no separate 'dependent' definition; dependence is the negation of LinearIndependent (Fintype.not_linearIndependent_iff characterizes it by a nontrivial zero combination)",
    ),
    "basis-vector-space": (
        "more_general", 0.9,
        [("Module.Basis", "defines")],
        "Module.Basis i R M is a basis indexed by i as an equivalence with the canonical free module; covers modules over semirings — strictly more general, and packaged as an equivalence rather than a property of a set",
    ),
    "dimension": (
        "reformulated", 0.85,
        [("Module.finrank", "defines")],
        "the dimension is Module.finrank R M (the common cardinality of bases, as a natural number, 0 for infinite-dimensional); mathlib also has Module.rank for the cardinal-valued version — finrank matches Judson's finite-dimensional usage",
    ),
    "kernel-of-transformation": (
        "none", 0.75,
        [],
        "LinearMap.ker exists in mathlib but outside the bounded linear-algebra slice (LinearAlgebra.Basis/Dimension/Finrank/Span/...) — it is not even a boundary node in this extraction, so there is nothing in scope to align to",
    ),
    "range-of-transformation": (
        "none", 0.75,
        [],
        "LinearMap.range is likewise outside the bounded extraction scope; nothing in scope to align to",
    ),
    "direct-sum-vector-spaces": (
        "none", 0.7,
        [],
        "direct sums of submodules live in Mathlib.LinearAlgebra.DirectSum.*, outside the bounded slice; no in-scope realization",
    ),
    "dual-space": (
        "none", 0.7,
        [],
        "Module.Dual exists in mathlib but outside the bounded extraction slice (not even as a boundary node with a statement); no in-scope realization",
    ),
    "dual-basis": (
        "none", 0.8,
        [],
        "dual bases are not in the bounded slice; no in-scope realization",
    ),
    "module-over-ring": (
        "exact", 0.9,
        [("Module", "defines")],
        "Judson's module over a ring is exactly mathlib's Module R M — the rare case where the typeclass-generality matches the textbook exactly",
    ),

    # ---------------- extension fields ----------------
    "extension-field": (
        "reformulated", 0.85,
        [("IntermediateField", "characterizes")],
        "Judson: E is an extension of F when F is a subfield of E. mathlib has no 'extension' type — extensions are algebra maps Algebra F E (injective homomorphisms) and the subextensions are IntermediateField F E. The algebraic content coincides but the packaging is different",
        ["extension-as-algebra"],
    ),
    "algebraic-element": (
        "exact", 0.85,
        [("IsIntegral", "defines")],
        "alpha algebraic over F — a zero of a nonzero polynomial over F — is exactly IsIntegral F alpha for the algebra (the integral-element predicate), modulo the nonzero-polynomial phrasing mathlib makes precise",
        ["extension-as-algebra"],
    ),
    "transcendental-element": (
        "reformulated", 0.75,
        [("IsIntegral", "characterizes")],
        "transcendental is the negation of algebraic; mathlib has no separate transcendence predicate in scope — it is the failure of IsIntegral",
    ),
    "algebraic-extension": (
        "exact", 0.85,
        [("Algebra.IsAlgebraic", "defines")],
        "an extension in which every element is algebraic is exactly the class Algebra.IsAlgebraic F E",
        ["extension-as-algebra"],
    ),
    "simple-extension": (
        "reformulated", 0.8,
        [("IntermediateField.adjoin", "characterizes")],
        "F(alpha) is IntermediateField.adjoin F {alpha} — mathlib has no separate 'simple extension' predicate; being generated by one element is a property of the adjoin construction",
        ["extension-as-algebra"],
    ),
    "algebraic-number": (
        "reformulated", 0.75,
        [("Algebra.IsAlgebraic", "characterizes")],
        "algebraic numbers are the elements algebraic over Q; mathlib has no dedicated algebraic-number type in scope (it is the algebraic closure of Q inside C as a typeclass instance)",
    ),
    "transcendental-number": (
        "none", 0.8,
        [],
        "no transcendental-number object exists in the extraction scope",
    ),
    "minimal-polynomial": (
        "exact", 0.9,
        [("minpoly", "defines")],
        "minpoly F alpha is exactly the monic polynomial of least degree with alpha as a root — mathlib proves unique, monic, irreducible as theorems about this definition",
    ),
    "degree-of-element": (
        "reformulated", 0.8,
        [("minpoly", "characterizes")],
        "the degree of alpha over F is the natural degree of minpoly F alpha; not a separate definition in mathlib",
    ),
    "finite-extension": (
        "reformulated", 0.8,
        [("Module.finrank", "characterizes")],
        "a finite extension is one with finite finrank over the base; mathlib uses the FiniteDimensional typeclass and [E:F] is Module.finrank F E — the degree is a defined function but 'finite extension' is a typeclass, not a definition",
        ["extension-as-algebra"],
    ),
    "algebraically-closed": (
        "exact", 0.85,
        [("IsAlgClosed", "defines")],
        "IsAlgClosed k is exactly the algebraically-closed predicate — every nonconstant polynomial over k splits/has a root",
    ),
    "algebraic-closure": (
        "exact", 0.85,
        [("AlgebraicClosure", "defines")],
        "AlgebraicClosure k is the algebraic closure of k as a type — mathlib's definition packages existence into the type itself, matching Judson's notion exactly in content",
    ),
    "splitting-field": (
        "reformulated", 0.8,
        [("Polynomial.SplittingField", "defines")],
        "Polynomial.SplittingField p is THE splitting field as a type constructed by adjoining roots; the property of being a splitting field (IsSplittingField) exists too — Judson's definition-by-minimality is reformulated as a construction plus a universal property",
    ),
    "constructible-number": (
        "none", 0.85,
        [],
        "straightedge-and-compass constructibility is not in mathlib's field theory scope; no realization",
    ),

    # ---------------- finite fields / coding ----------------
    "separable-polynomial": (
        "exact", 0.9,
        [("Polynomial.Separable", "defines")],
        "Polynomial.Separable f is exactly separability — relatively prime to its derivative / distinct roots in a splitting field",
    ),
    "separable-extension": (
        "exact", 0.85,
        [("Algebra.IsSeparable", "defines")],
        "Algebra.IsSeparable F E is exactly the all-elements-separable extension property",
        ["extension-as-algebra"],
    ),
    "formal-derivative": (
        "exact", 0.9,
        [("Polynomial.derivative", "defines")],
        "the formal derivative is Polynomial.derivative — boundary node in this extraction, but the definition itself is in scope transitively",
    ),
    "galois-field": (
        "exact", 0.9,
        [("GaloisField", "defines")],
        "GaloisField p n is exactly Judson's GF(p^n) — the unique finite field of order p^n",
    ),
    "frobenius-map": (
        "exact", 0.85,
        [("FiniteField.frobeniusAlgEquivOfAlgebraic", "defines")],
        "the Frobenius automorphism alpha -> alpha^p is FiniteField.frobeniusAlgEquivOfAlgebraic (and the ring-theoretic frobeniusAlgHom) — mathlib packages it as an algebra equivalence, exactly the automorphism Judson describes",
    ),
    "cyclic-code": (
        "none", 0.9,
        [],
        "coding theory is outside mathlib's algebra scope entirely; no realization",
    ),
    "polynomial-code": (
        "none", 0.9,
        [],
        "coding theory is outside mathlib's algebra scope; no realization",
    ),
    "generator-polynomial": (
        "none", 0.9,
        [],
        "coding theory is outside mathlib's algebra scope; no realization",
    ),
    "vandermonde-matrix": (
        "none", 0.8,
        [],
        "the Vandermonde matrix lives in Mathlib.LinearAlgebra.Vandermonde / matrix theory outside the bounded slice; no in-scope realization",
    ),
    "vandermonde-determinant": (
        "none", 0.8,
        [],
        "as for the matrix — outside the extraction scope",
    ),
    "bch-code": (
        "none", 0.9,
        [],
        "coding theory is outside mathlib's algebra scope entirely; no realization",
    ),
    "error-polynomial": (
        "none", 0.9,
        [],
        "coding theory is outside mathlib's algebra scope; no realization",
    ),
    "syndrome": (
        "none", 0.9,
        [],
        "coding theory is outside mathlib's algebra scope; no realization",
    ),
    "error-locator-polynomial": (
        "none", 0.9,
        [],
        "coding theory is outside mathlib's algebra scope; no realization",
    ),

    # ---------------- galois theory ----------------
    "galois-group": (
        "reformulated", 0.85,
        [("IntermediateField.fixingSubgroup", "characterizes")],
        "G(E/F) in mathlib is Gal(E/F) = the type of F-algebra automorphisms of E (E ~=a[F] E); the Galois group as an object exists but the primary vocabulary is the fixingSubgroup/automorphism-group-as-type — the notation-ized group is a type, not a subgroup of a larger ambient",
        ["extension-as-algebra"],
    ),
    "conjugate-elements-field": (
        "none", 0.7,
        [],
        "mathlib talks about conjugates via the orbit of the Galois action or roots of the minimal polynomial; no standalone 'conjugate elements' predicate in scope",
    ),
    "conjugate-fields": (
        "none", 0.7,
        [],
        "conjugate intermediate fields appear inside the normal-closure machinery, not as a defined predicate in scope",
    ),
    "root-multiplicity": (
        "reformulated", 0.8,
        [("Polynomial.rootMultiplicity", "defines")],
        "Polynomial.rootMultiplicity a p is exactly the multiplicity of a as a root — mathlib's definition matches, though outside the bounded slice as a statement-carrying node it appears via Polynomial roots files",
    ),
    "simple-root": (
        "none", 0.75,
        [],
        "simple root is not a separate definition in mathlib — it is rootMultiplicity = 1 or the separability machinery; nothing to align",
    ),
    "primitive-element": (
        "reformulated", 0.8,
        [("IntermediateField.adjoin", "characterizes")],
        "a primitive element alpha is one with F(alpha) = the whole extension (adjoin F {alpha} = top); a property, not a definition, in mathlib",
    ),
    "fixed-field": (
        "exact", 0.9,
        [("IntermediateField.fixedField", "defines")],
        "IntermediateField.fixedField G is exactly the fixed field of a subgroup of automorphisms — same definition",
    ),
    "normal-extension": (
        "exact", 0.85,
        [("Normal", "defines")],
        "mathlib's Normal F E class (every minimal polynomial of an element of E splits in E) is exactly Judson's normal extension",
        ["extension-as-algebra"],
    ),
    "extension-by-radicals": (
        "none", 0.85,
        [],
        "radical extensions are not part of mathlib's field theory in scope; the solvability machinery in mathlib is not yet formalized at textbook level",
    ),
    "solvable-by-radicals": (
        "none", 0.85,
        [],
        "as for extension-by-radicals — not in mathlib scope",
    ),
    "discriminant": (
        "none", 0.7,
        [],
        "the polynomial discriminant exists in mathlib's ring theory but outside this extraction's scope; nothing in scope to align",
    ),
}
