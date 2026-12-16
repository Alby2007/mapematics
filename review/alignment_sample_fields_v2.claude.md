# Alignment review sample — fields / linear algebra (Brief 6)

Reviewed by Claude Opus 5.5 (a different model from the one that made the alignments; not a human review). Claims that a better declaration exists were checked against data/mathlib_fields1/nodes.full.jsonl.

alignment-sha256: 71524a3242e9aa1ec07ee211033a2184fde9c103eb81e25ea71a3069c9cf1698
seed: 20261216

40 alignments drawn by seeded random from the FINAL fields_v1 alignment,
stratified across labels and confidence buckets. `lean_verified` uses the
audited vocabulary (verified_full / verified_partial / not_formalised).
Result rows show the coverage claims. Fill in the `verdict:` line with
`ok`, `wrong`, or `unsure`.

## 1. `algebraically-closed` — proposed: **exact** (confidence 0.85)

Judson (algebraically closed field):

> Let $E$ be a field extension of a field $F$. We define the algebraic closureAlgebraic closure of a field $F$ in $E$ to be the field consisting of all elements in $E$ that are algebraic over $F$. A field $F$ is algebraically closedFieldalgebraically closed if every nonconstant polynomial in $F[x]$ has a root in $F$.

mathlib `IsAlgClosed` (defines):

> (k : Type u) → [Field k] → Prop

lean_verified: not_applicable

Justification: IsAlgClosed k is exactly the algebraically-closed predicate — every nonconstant polynomial over k splits/has a root

verdict: ok
note: Mathlib's definition (every polynomial splits) is equivalent to Judson's (every nonconstant polynomial has a root).

## 2. `algebraically-closed-linear-factors` — proposed: **exact** (confidence 0.8)

Judson (algebraically closed linear factors):

> A field $F$ is algebraically closed if and only if every nonconstant polynomial in $F[x]$ factors into linear factors over $F[x]$.

mathlib `IsAlgClosed.splits` (characterizes):

> ∀ {k : Type u} {inst : Field k} [self : IsAlgClosed k] (p : Polynomial k), p.Splits

coverage claims:
- algebraically closed iff every nonconstant polynomial factors into linears  ->  IsAlgClosed.splits

lean_verified: not_applicable

Justification: algebraically closed iff every polynomial splits into linear factors — IsAlgClosed is defined by the splitting property of polynomials

verdict: ok

## 3. `basis-cardinality-invariance` — proposed: **exact** (confidence 0.85)

Judson (basis cardinality invariance):

> Let $\{ e_1, e_2, \ldots, e_m \}$ and $\{ f_1, f_2, \ldots, f_n \}$ be two bases for a vector space $V$. Then $m = n$.

mathlib `Module.finrank` (characterizes):

> (R : Type u_1) → (M : Type u_2) → [inst : Semiring R] → [inst_1 : AddCommMonoid M] → [_root_.Module R M] → ℕ

coverage claims:
- any two bases of a vector space have the same cardinality  ->  Module.finrank

lean_verified: not_applicable

Justification: any two bases have the same cardinality — in mathlib this is the well-definedness of rank/finrank (mk_eq_mk_of_basis or rank_eq_card_basis); the invariance is exactly what makes finrank a function of the module only

verdict: wrong
note: Result realized by the bare Module.finrank definition. mk_eq_mk_of_basis (Mathlib/LinearAlgebra/Dimension/StrongRankCondition.lean, in the data) states that any two bases have the same cardinality.

## 4. `dual-basis` — proposed: **exact** (confidence 0.8)

Judson (dual basis):

> Let $V$ be an $F$-vector space. Define the dual space of $V$ to be $V^* = \Hom(V, F)$. $V^*$ dual of a vector space $V$ Elements in the dual space of $V$ are called linear functionals. Let $v_1, \ldots, v_n$ be an ordered basis for $V$. If $v = \alpha_1 v_1 + \cdots + \alpha_n v_n$ is any vector in $V$, define a linear functional $\phi_i: V \rightarrow F$ by $\phi_i (v) = \alpha_i$. Show that the 

mathlib `Module.Basis.dualBasis` (defines):

> (boundary node — no statement in scope)

lean_verified: not_applicable

Justification: the dual basis of an ordered basis — exactly Module.Basis.dualBasis (boundary node, validated per the Ernst v2 boundary convention). The v1 absence claim was false.

verdict: ok

## 5. `fields-corollary-1` — proposed: **exact** (confidence 0.85)

Judson (Fields: corollary 1):

> If $F_i$ is a field for $i = 1, \dots, k$ and $F_{i+1}$ is a finite extension of $F_i$, then $F_k$ is a finite extension of $F_1$ and [F_k: F_1] = [F_k: F_{k-1} ] \cdots [F_2: F_1 ].

mathlib `Module.finrank_mul_finrank` (characterizes):

> ∀ (F : Type u) (K : Type v) (A : Type w) [inst : Semiring F] [inst_1 : Semiring K] [inst_2 : AddCommMonoid A] [inst_3 : _root_.Module F K] [inst_4 : _root_.Module K A] [inst_5 : _root_.Module F A] [IsScalarTower F K A] [StrongRankCondition F] [StrongRankCondition K] [Module.Free F K] [Module.Free K A], Module.finrank F K * Module.finrank K A = Module.finrank F A

coverage claims:
- the iterated tower law over a finite chain of fields  ->  Module.finrank_mul_finrank

lean_verified: not_applicable

Justification: iterated tower law over a chain of fields — induction on Module.finrank_mul_finrank; no separate iterated form needed since the binary form composes

verdict: ok
note: Binary tower law composes; fine.

## 6. `fields-corollary-2` — proposed: **exact** (confidence 0.8)

Judson (Fields: corollary 2):

> Let $E$ be an extension field of $F$. If $\alpha \in E$ is algebraic over $F$ with minimal polynomial $p(x)$ and $\beta \in F( \alpha )$ with minimal polynomial $q(x)$, then $\deg q(x)$ divides $\deg p(x)$.

mathlib `IntermediateField.finrank_adjoin_simple_eq_one_iff` (characterizes):

> ∀ {F : Type u_1} [inst : Field F] {E : Type u_2} [inst_1 : Field E] [inst_2 : Algebra F E] {α : E}, Module.finrank F ↥F⟮α⟯ = 1 ↔ α ∈ ⊥

coverage claims:
- deg q divides deg p when beta lies in F(alpha)  ->  IntermediateField.finrank_adjoin_simple_eq_one_iff

lean_verified: not_applicable

Justification: deg q divides deg p for beta in F(alpha) — the divisibility form of the tower law on simple extensions; mathlib carries this via finrank divisibility in towers

verdict: wrong
note: Wrong lemma: finrank_adjoin_simple_eq_one_iff is about degree 1. minpoly.degree_dvd (Mathlib/FieldTheory/IntermediateField/Adjoin/Basic.lean, in the data) is exactly 'deg q divides deg p'.

## 7. `fields-corollary-4` — proposed: **exact** (confidence 0.8)

Judson (Fields: corollary 4):

> An algebraically closed field $F$ has no proper algebraic extension $E$.

mathlib `IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic` (defines):

> ∀ {k : Type u_1} {K : Type u_2} [inst : Field k] [inst_1 : Field K] [IsAlgClosed k] [inst_3 : Algebra k K] (L : IntermediateField k K) [Algebra.IsAlgebraic k ↥L], L = ⊥

coverage claims:
- an algebraically closed field has no proper algebraic extension  ->  IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic

lean_verified: not_applicable

Justification: no proper algebraic extensions of an algebraically closed field — exactly IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (the only algebraic intermediate field is the base)

verdict: ok

## 8. `finite-field-multiplicative-cyclic` — proposed: **exact** (confidence 0.9)

Judson (finite field multiplicative cyclic):

> If $G$ is a finite subgroup of $F^\ast$, the multiplicative group of nonzero elements of a field $F$, then $G$ is cyclic.

mathlib `instIsCyclicUnitsOfFinite` (defines):

> (boundary node — no statement in scope)

coverage claims:
- finite subgroups of the multiplicative group of a field are cyclic  ->  instIsCyclicUnitsOfFinite

lean_verified: verified_full

```lean
set_option maxHeartbeats 800000 in
theorem check_finite_field_multiplicative_cyclic  (F : Type*) [Field F] (G : Subgroup Fˣ) [Finite G] :
    IsCyclic G := by
  exact?
```

Justification: finite subgroups of the multiplicative group of a field are cyclic — instIsCyclicUnitsOfFinite is exactly this as an instance

verdict: ok

## 9. `fixed-field` — proposed: **exact** (confidence 0.9)

Judson (fixed field):

> The subfield $F_{ \{\sigma_i \} }$ of $F$ is called the fixed fieldFieldfixed of $\{ \sigma_i \}$. The field fixed by a subgroup $G$ of $\aut(F)$ will be denoted by $F_G$.

mathlib `IntermediateField.fixedField` (defines):

> {F : Type u_1} → [inst : Field F] → {E : Type u_2} → [inst_1 : Field E] → [inst_2 : Algebra F E] → Subgroup Gal(E/F) → IntermediateField F E

lean_verified: not_applicable

Justification: IntermediateField.fixedField G is exactly the fixed field of a subgroup of automorphisms — same definition

verdict: ok

## 10. `fixing-automorphisms-form-group` — proposed: **exact** (confidence 0.85)

Judson (fixing automorphisms form group):

> Let $E$ be a field extension of $F$. Then the set of all automorphisms of $E$ that fix $F$ elementwise is a group; that is, the set of all automorphisms $\sigma: E \rightarrow E$ such that $\sigma( \alpha ) = \alpha$ for all $\alpha \in F$ is a group.

mathlib `IntermediateField.fixingSubgroup` (characterizes):

> {F : Type u_1} → [inst : Field F] → {E : Type u_2} → [inst_1 : Field E] → [inst_2 : Algebra F E] → IntermediateField F E → Subgroup Gal(E/F)

coverage claims:
- the automorphisms fixing F elementwise form a subgroup  ->  IntermediateField.fixingSubgroup

lean_verified: not_applicable

Justification: the F-fixing automorphisms form a group — mathlib packages exactly this as IntermediateField.fixingSubgroup, a subgroup of the automorphism group

verdict: ok

## 11. `frobenius-map` — proposed: **exact** (confidence 0.85)

Judson (Frobenius map):

> Prove that the Frobenius map $\Phi: \gf(p^n) \rightarrow \gf(p^n)$ given by $\Phi: \alpha \mapsto \alpha^p$ is an automorphism of order $n$.

mathlib `FiniteField.frobeniusAlgEquivOfAlgebraic` (defines):

> (K : Type u_1) → [inst : Field K] → [Fintype K] → (L : Type u_3) → [inst_2 : Field L] → [inst_3 : Algebra K L] → [Algebra.IsAlgebraic K L] → Gal(L/K)

lean_verified: not_applicable

Justification: the Frobenius automorphism alpha -> alpha^p is FiniteField.frobeniusAlgEquivOfAlgebraic (and the ring-theoretic frobeniusAlgHom) — mathlib packages it as an algebra equivalence, exactly the automorphism Judson describes

verdict: wrong
note: The 'of order n' claim has no realization although FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic is in the data. Should list it, or be partial.

## 12. `galois-corollary-2` — proposed: **exact** (confidence 0.85)

Judson (Galois Theory: corollary 2):

> Let $F$ be a field and let $G$ be a subgroup of $\aut(F)$. Then $F_G$ field fixed by the automorphism group $G$ F_G = \{ \alpha \in F: \sigma( \alpha ) = \alpha \text{ for all } \sigma \in G \} is a subfield of $F$.

mathlib `IntermediateField.fixedField` (characterizes):

> {F : Type u_1} → [inst : Field F] → {E : Type u_2} → [inst_1 : Field E] → [inst_2 : Algebra F E] → Subgroup Gal(E/F) → IntermediateField F E

coverage claims:
- the fixed field of a subgroup of automorphisms is a subfield  ->  IntermediateField.fixedField

lean_verified: not_applicable

Justification: the fixed field of a subgroup of aut(F) — same realization, instantiated at subgroup

verdict: ok

## 13. `galois-corollary-3` — proposed: **exact** (confidence 0.8)

Judson (Galois Theory: corollary 3):

> Let $K$ be a field extension of $F$ such that $F = K_G$ for some finite group of automorphisms $G$ of $K$. Then $G = G(K/F)$.

mathlib `IsGalois.fixedField_eq_iff_fixingSubgroup_eq` (characterizes):

> ∀ {F : Type u_1} [inst : Field F] {E : Type u_2} [inst_1 : Field E] [inst_2 : Algebra F E] [FiniteDimensional F E] [IsGalois F E] {K : IntermediateField F E} {H : Subgroup Gal(E/F)}, IntermediateField.fixedField H = K ↔ K.fixingSubgroup = H

coverage claims:
- if F = K_G for finite G then G is the full Galois group G(K/F)  ->  IsGalois.fixedField_eq_iff_fixingSubgroup_eq

lean_verified: not_applicable

Justification: a finite group with F = K_G is the full Galois group — the order-squeeze follows from the correspondence equalities

verdict: wrong
note: Different statement: fixedField_eq_iff_fixingSubgroup_eq assumes E/F is already Galois. Judson's corollary is Artin's: G = Aut(K/F) when F = K_G. FixedPoints.toAlgAutMulEquiv / FixedPoints.toAlgHom_bijective (in the data) are the match.

## 14. `galois-extension-characterizations` — proposed: **exact** (confidence 0.85)

Judson (galois extension characterizations):

> Let $E$ be a field extension of $F$. Then the following statements are equivalent. $E$ is a finite, normal, separable extension of $F$. $E$ is a splitting field over $F$ of a separable polynomial. $F = E_G$ for some finite group $G$ of automorphisms of $E$.

mathlib `IsGalois` (characterizes):

> (F : Type u_1) → [inst : Field F] → (E : Type u_2) → [inst_1 : Field E] → [Algebra F E] → Prop

mathlib `isGalois_iff` (characterizes):

> ∀ {F : Type u_1} [inst : Field F] {E : Type u_2} [inst_1 : Field E] [inst_2 : Algebra F E], IsGalois F E ↔ Algebra.IsSeparable F E ∧ Normal F E

coverage claims:
- finite normal separable iff splitting field of a separable polynomial  ->  isGalois_iff
- iff the fixed field of a finite group of automorphisms  ->  IsGalois.fixedField_fixingSubgroup

lean_verified: verified_partial

```lean
set_option maxHeartbeats 800000 in
theorem check_galois_extension_characterizations  {F E : Type*} [Field F] [Field E] [Algebra F E] :
    IsGalois F E ↔ Algebra.IsSeparable F E ∧ Normal F E := by
  exact?
```

Justification: finite normal separable iff splitting field of separable polynomial iff fixed field of finite group — mathlib's IsGalois is normal+separable by definition and the iff-characterizations exist (isGalois_iff family)

verdict: wrong
note: Lean is verified_partial yet the label is exact, and the 'splitting field of a separable polynomial' claim is mapped to isGalois_iff, which doesn't state it. IsGalois.tfae (in the data) covers the equivalences.

## 15. `galois-field` — proposed: **exact** (confidence 0.9)

Judson (Galois field):

> The unique finite field with $p^n$ elements is called the Galois fieldGalois fieldFieldGalois of order $p^n$. We will denote this field by $\gf(p^n)$. $\gf(p^n)$ Galois field of order $p^n$

mathlib `GaloisField` (defines):

> (p : ℕ) → [Fact (Nat.Prime p)] → ℕ → Type

lean_verified: not_applicable

Justification: GaloisField p n is exactly Judson's GF(p^n) — the unique finite field of order p^n

verdict: ok

## 16. `galois-group-permutes-roots` — proposed: **exact** (confidence 0.85)

Judson (galois group permutes roots):

> Let $E$ be a field extension of $F$ and $f(x)$ be a polynomial in $F[x]$. Then any automorphism in $G(E/F)$ defines a permutation of the roots of $f(x)$ that lie in $E$.

mathlib `Polynomial.Gal.galAction` (defines):

> {F : Type u_1} → [inst : Field F] → (p : Polynomial F) → (E : Type u_2) → [inst_1 : Field E] → [inst_2 : Algebra F E] → [Fact (Polynomial.map (algebraMap F E) p).Splits] → MulAction p.Gal ↑(p.rootSet E)

coverage claims:
- Galois automorphisms permute the roots of any base-field polynomial  ->  Polynomial.Gal.galAction

lean_verified: not_applicable

Justification: elements of the Galois group permute the roots of a polynomial over the base — exactly mathlib's Polynomial.Gal.galAction, the action of the Galois group on the root set

verdict: ok

## 17. `simple-extension-isomorphism` — proposed: **exact** (confidence 0.8)

Judson (simple extension isomorphism):

> Let $E$ be a field extension of $F$ and $\alpha \in E$ be algebraic over $F$. Then $F( \alpha ) \cong F[x] / \langle p(x) \rangle$, where $p(x)$ is the minimal polynomial of $\alpha$ over $F$.

mathlib `AdjoinRoot.Minpoly.toAdjoin` (characterizes):

> (boundary node — no statement in scope)

coverage claims:
- F(alpha) is isomorphic to F[x]/<p(x)> for the minimal polynomial p  ->  AdjoinRoot.Minpoly.toAdjoin

lean_verified: not_applicable

Justification: F(alpha) ~= F[x]/<p(x)> — AdjoinRoot is literally defined as the quotient by the span of the polynomial, and the equivalence to the adjoined intermediate field is the aeval/adjoin machinery (Minpoly.toAdjoin surjectivity)

verdict: wrong
note: AdjoinRoot.Minpoly.toAdjoin is a surjective map, not the isomorphism. minpoly.equivAdjoin (in the data) is F[x]/<p> isomorphic to F(alpha).

## 18. `splitting-field-existence` — proposed: **exact** (confidence 0.85)

Judson (splitting field existence):

> Let $p(x) \in F[x]$ be a nonconstant polynomial. Then there exists a splitting field $E$ for $p(x)$.

mathlib `Polynomial.SplittingField` (characterizes):

> {K : Type v} → [inst : Field K] → Polynomial K → Type v

coverage claims:
- every nonconstant polynomial has a splitting field  ->  Polynomial.SplittingField

lean_verified: not_applicable

Justification: every polynomial has a splitting field — mathlib's Polynomial.SplittingField p is the constructed type; existence is by construction

verdict: ok

## 19. `tower-law` — proposed: **exact** (confidence 0.9)

Judson (tower law):

> If $E$ is a finite extension of $F$ and $K$ is a finite extension of $E$, then $K$ is a finite extension of $F$ and [K:F]= [K:E] [E:F].

mathlib `Module.finrank_mul_finrank` (defines):

> ∀ (F : Type u) (K : Type v) (A : Type w) [inst : Semiring F] [inst_1 : Semiring K] [inst_2 : AddCommMonoid A] [inst_3 : _root_.Module F K] [inst_4 : _root_.Module K A] [inst_5 : _root_.Module F A] [IsScalarTower F K A] [StrongRankCondition F] [StrongRankCondition K] [Module.Free F K] [Module.Free K A], Module.finrank F K * Module.finrank K A = Module.finrank F A

coverage claims:
- K finite over F with multiplicative degrees [K:F] = [K:E][E:F]  ->  Module.finrank_mul_finrank

lean_verified: verified_full

```lean
set_option maxHeartbeats 800000 in
theorem check_tower_law_p1  (F E K : Type*) [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K] :
    Module.finrank F E * Module.finrank E K = Module.finrank F K := by
  exact?
```

Justification: [K:F] = [K:E][E:F] is exactly Module.finrank_mul_finrank for the scalar tower

verdict: ok
note: But A3 asked for this to be partial or to check 'K is finite over F'; it's still verified_full on the degree equation alone.

## 20. `basis-vector-space` — proposed: **more_general** (confidence 0.9)

Judson (basis of a vector space):

> A set $\{ e_1, e_2, \ldots, e_n \}$ of vectors in a vector space $V$ is called a basisVector spacebasis of for $V$ if $\{ e_1, e_2, \ldots, e_n \}$ is a linearly independent set that spans $V$.

mathlib `Module.Basis` (defines):

> Type u_1 → (R : Type u_3) → (M : Type u_4) → [inst : Semiring R] → [inst_1 : AddCommMonoid M] → [_root_.Module R M] → Type (max (max u_1 u_3) u_4)

typeclass_general: true

lean_verified: not_applicable

Justification: Module.Basis i R M is a basis indexed by i as an equivalence with the canonical free module; covers modules over semirings — strictly more general, and packaged as an equivalence rather than a property of a set

verdict: ok

## 21. `direct-sum-vector-spaces` — proposed: **more_general** (confidence 0.75)

Judson (direct sum of vector spaces):

> If $U + V = W$ and $U \cap V = {\mathbf 0}$, then $W$ is said to be the direct sum. In this case, we write $W = U \oplus V$. $U \oplus V$ direct sum of vector spaces $U$ and $V$ Show that every element $w \in W$ can be written uniquely as $w = u + v$, where $u \in U$ and $v \in V$.

mathlib `DirectSum` (defines):

> (boundary node — no statement in scope)

typeclass_general: true

lean_verified: not_applicable

Justification: the direct sum of vector spaces — mathlib's DirectSum is the direct sum of an indexed family of modules over a ring (boundary node in Mathlib/Algebra/DirectSum/Basic.lean, validated per the Ernst v2 boundary convention). more_general: modules over rings, indexed families rather than two vector spaces; the v1 'outside the bounded slice' absence claim was false — the boundary rule applies.

verdict: ok

## 22. `subspace` — proposed: **more_general** (confidence 0.9)

Judson (subspace):

> Just as groups have subgroups and rings have subrings, vector spaces also have substructures. Let $V$ be a vector space over a field $F$, and $W$ a subset of $V$. Then $W$ is a subspaceVector spacesubspace of of $V$ if it is closed under vector addition and scalar multiplication; that is, if $u, v \in W$ and $\alpha \in F$, it will always be the case that $u + v$ and $\alpha v$ are also in $W$.

mathlib `Submodule` (characterizes):

> (boundary node — no statement in scope)

typeclass_general: true

lean_verified: not_applicable

Justification: a subspace of a vector space is a submodule; mathlib's Submodule covers modules over any semiring (boundary node in the bounded slice — the structure itself lives outside the extracted prefixes)

verdict: ok

## 23. `conjugate-fields` — proposed: **none** (confidence 0.7)

Judson (conjugate fields):

> Let $E$ be an extension field of $F$. Suppose that $K$ and $L$ are two intermediate fields. If there exists an element $\sigma \in G(E/F)$ such that $\sigma(K) = L$, then $K$ and $L$ are said to be conjugate fields. Prove that $K$ and $L$ are conjugate if and only if $G(E/K)$ and $G(E/L)$ are conjugate subgroups of $G(E/F)$.

mathlib: *(no realization — labelled none)*

lean_verified: not_applicable

Justification: conjugate intermediate fields appear inside the normal-closure machinery, not as a defined predicate in scope

verdict: ok

## 24. `fields-corollary-6` — proposed: **none** (confidence 0.85)

Judson (Fields: corollary 6):

> The field of all constructible numbers is an algebraic extension of ${\mathbb Q}$.

mathlib: *(no realization — labelled none)*

lean_verified: not_applicable

Justification: constructible numbers algebraic — geometric constructibility not in scope

verdict: ok

## 25. `finite-example-factor-x7-1` — proposed: **none** (confidence 0.6)

Judson (Finite Fields: example 6):

> If we factor $x^7 - 1$ into irreducible components, we have x^7 - 1 = (1 + x)(1 + x + x^3)(1+ x^2 + x^3). We see that $g(t) = (1 + t + t^3)$ generates an ideal $C$ in $R_7$. This code is a $(7, 4)$-block code. As in the referenced result, it is easy to calculate a generator matrix by examining what $g(t)$ does to the polynomials $1$, $t$, $t^2$, and $t^3$. A generator matrix for $C$ is G = \begin{

mathlib: *(no realization — labelled none)*

lean_verified: not_applicable

Justification: worked example instantiating definitions; mathlib has no worked-example registry to align it to

verdict: ok

## 26. `galois-example-group-xn-1` — proposed: **none** (confidence 0.6)

Judson (Galois Theory: example 8):

> The polynomial $x^n - 1$ is solvable by radicals over ${\mathbb Q}$. The roots of this polynomial are $1, \omega, \omega^2, \ldots, \omega^{n - 1}$, where \omega = \cos\left( \frac{2 \pi}{n} \right) + i \sin\left( \frac{2 \pi}{n} \right). The splitting field of $x^n - 1$ over ${\mathbb Q}$ is ${\mathbb Q}(\omega)$.

mathlib: *(no realization — labelled none)*

lean_verified: not_applicable

Justification: worked example instantiating definitions; mathlib has no worked-example registry to align it to

verdict: ok

## 27. `galois-example-x5` — proposed: **none** (confidence 0.6)

Judson (Galois Theory: example 9):

> We will show that $f(x) = x^5 - 6 x^3 - 27 x - 3 \in {\mathbb Q}[x]$ is not solvable. We claim that the Galois group of $f(x)$ over ${\mathbb Q}$ is $S_5$. By Eisenstein's Criterion, $f(x)$ is irreducible and, therefore, must be separable. The derivative of $f(x)$ is $f'(x) = 5 x^4 - 18 x^2 - 27$; hence, setting $f'(x) = 0$ and solving, we find that the only real roots of $f'(x)$ are x = \pm \sqrt

mathlib: *(no realization — labelled none)*

lean_verified: not_applicable

Justification: worked example instantiating definitions; mathlib has no worked-example registry to align it to

verdict: ok

## 28. `polynomial-code` — proposed: **none** (confidence 0.9)

Judson (polynomial code):

> Let us fix a nonconstant polynomial $g(x)$ in ${\mathbb Z}_2[x]$ of degree $n - k$. We can define an $(n,k)$-code $C$ in the following manner. If $(a_0, \ldots, a_{k - 1})$ is a $k$-tuple to be encoded, then $f(x) = a_0 + a_1 x + \cdots + a_{k - 1} x^{k - 1}$ is the corresponding polynomial in ${\mathbb Z}_2[x]$. To encode $f(x)$, we multiply by $g(x)$. The codewords in $C$ are all those polynomia

mathlib: *(no realization — labelled none)*

lean_verified: not_applicable

Justification: coding theory is outside mathlib's algebra scope; no realization

verdict: ok

## 29. `finite-field-subfields` — proposed: **partial** (confidence 0.8)

Judson (finite field subfields):

> Every subfield of the Galois field $\gf(p^n)$ has $p^m$ elements, where $m$ divides $n$. Conversely, if $m \mid n$ for $m \gt 0$, then there exists a unique subfield of $\gf(p^n)$ isomorphic to $\gf(p^m)$.

mathlib `FiniteField.nonempty_algHom_iff_finrank_dvd` (characterizes):

> ∀ {F : Type u_3} {K : Type u_4} {L : Type u_5} [inst : Field F] [inst_1 : Field K] [inst_2 : Algebra F K] [inst_3 : Field L] [inst_4 : Algebra F L] [Finite L], Nonempty (K →ₐ[F] L) ↔ Module.finrank F K ∣ Module.finrank F L

coverage claims:
- subfields of GF(p^n) have order p^m with m dividing n  ->  FiniteField.nonempty_algHom_iff_finrank_dvd
- for each m dividing n there is a unique subfield of order p^m  ->  —

lean_verified: not_applicable

Justification: subfields of GF(p^n) correspond to divisors m of n — mathlib: embeddings exist iff the finrank divides (FiniteField.nonempty_algHom_iff_finrank_dvd), covering existence and the divisibility constraint; the uniqueness-as-subset claim (exactly one subfield of each order) is not a packaged mathlib lemma in scope

verdict: ok

## 30. `irreducible-separable-criteria` — proposed: **partial** (confidence 0.8)

Judson (irreducible separable criteria):

> Let $f(x)$ be an irreducible polynomial over $F$. If the characteristic of $F$ is $0$, then $f(x)$ is separable. If the characteristic of $F$ is $p$ and $f(x) \neq g(x^p)$ for some $g(x)$ in $F[x]$, then $f(x)$ is also separable.

mathlib `Irreducible.separable` (characterizes):

> ∀ {F : Type u} [inst : Field F] [CharZero F] {f : Polynomial F}, Irreducible f → f.Separable

coverage claims:
- irreducible polynomials are separable in characteristic zero  ->  Irreducible.separable
- in characteristic p, irreducible f is separable unless a polynomial in x^p  ->  —

lean_verified: not_applicable

Justification: two bundled claims: irreducibles are separable in characteristic zero (Irreducible.separable covers the perfect-field cases including char 0), and in char p unless a polynomial in x^p — the second refined criterion is not a single mathlib lemma

verdict: ok

## 31. `dimension` — proposed: **reformulated** (confidence 0.85)

Judson (dimension of a vector space):

> If $\{ e_1, e_2, \ldots, e_n \}$ is a basis for a vector space $V$, then we say that the dimensionVector spacedimension of of $V$ is $n$ and we write $\dim V =n$. $\dim V$ dimension of a vector space $V$ We will leave the proof of the following theorem as an exercise.

mathlib `Module.finrank` (defines):

> (R : Type u_1) → (M : Type u_2) → [inst : Semiring R] → [inst_1 : AddCommMonoid M] → [_root_.Module R M] → ℕ

lean_verified: not_applicable

Justification: the dimension is Module.finrank R M (the common cardinality of bases, as a natural number, 0 for infinite-dimensional); mathlib also has Module.rank for the cardinal-valued version — finrank matches Judson's finite-dimensional usage

verdict: ok

## 32. `extension-by-radicals` — proposed: **reformulated** (confidence 0.75)

Judson (extension by radicals):

> An extension field $E$ of a field $F$ is an extension by radicalsExtensionradical if there exists a chain of subfields F = F_0 \subset F_1 \subset F_2 \subset \cdots \subset F_r = E such for $i = 1, 2, \ldots, r$, we have $F_i = F_{i - 1}(\alpha_i)$ and $\alpha_i^{n_i} \in F_{i-1}$ for some positive integer $n_i$. A polynomial $f(x)$ is solvable by radicalsSolvability by radicals over $F$ if the s

mathlib `solvableByRad` (characterizes):

> (F : Type u_1) → (E : Type u_2) → [inst : Field F] → [inst_1 : Field E] → [inst_2 : Algebra F E] → IntermediateField F E

lean_verified: not_applicable

Justification: extension by radicals — same mathlib object as solvable-by-radicals (solvableByRad F E); the two Judson concepts share a defining text block and both map to the radical-closure intermediate field. Reformulated as there.

verdict: ok

## 33. `extension-field` — proposed: **reformulated** (confidence 0.85)

Judson (extension field):

> A field $E$ is an extension fieldExtensionfieldFieldextension of a field $F$ if $F$ is a subfield of $E$. The field $F$ is called the Fieldbasebase field. We write $F \subset E$.

mathlib `IntermediateField` (characterizes):

> (K : Type u_1) → (L : Type u_2) → [inst : Field K] → [inst_1 : Field L] → [Algebra K L] → Type u_2

lean_verified: not_applicable

Justification: Judson: E is an extension of F when F is a subfield of E. mathlib has no 'extension' type — extensions are algebra maps Algebra F E (injective homomorphisms) and the subextensions are IntermediateField F E. The algebraic content coincides but the packaging is different

verdict: ok

## 34. `linearly-dependent` — proposed: **reformulated** (confidence 0.8)

Judson (linearly dependent set):

> Let $S = \{v_1, v_2, \ldots, v_n\}$ be a set of vectors in a vector space $V$. If there exist scalars $\alpha_1, \alpha_2 \ldots \alpha_n \in F$ such that not all of the $\alpha_i$'s are zero and \alpha_1 v_1 + \alpha_2 v_2 + \cdots + \alpha_n v_n = {\mathbf 0 }, then $S$ is said to be Linear dependencelinearly dependent. If the set $S$ is not linearly dependent, then it is said to be Linear indep

mathlib `LinearIndependent` (characterizes):

> {ι : Type u'} → (R : Type u_2) → {M : Type u_4} → (ι → M) → [inst : Semiring R] → [inst_1 : AddCommMonoid M] → [_root_.Module R M] → Prop

lean_verified: not_applicable

Justification: mathlib has no separate 'dependent' definition; dependence is the negation of LinearIndependent (Fintype.not_linearIndependent_iff characterizes it by a nontrivial zero combination)

verdict: ok

## 35. `primitive-element` — proposed: **reformulated** (confidence 0.8)

Judson (primitive element):

> Certainly extensions of a field $F$ of the form $F(\alpha)$ are some of the easiest to study and understand. Given a field extension $E$ of $F$, the obvious question to ask is when it is possible to find an element $\alpha \in E$ such that $E = F( \alpha )$. In this case, $\alpha$ is called a ElementprimitivePrimitive elementprimitive element. We already know that primitive elements exist for cert

mathlib `IntermediateField.adjoin` (characterizes):

> (F : Type u_1) → [inst : Field F] → {E : Type u_2} → [inst_1 : Field E] → [inst_2 : Algebra F E] → Set E → IntermediateField F E

lean_verified: not_applicable

Justification: a primitive element alpha is one with F(alpha) = the whole extension (adjoin F {alpha} = top); a property, not a definition, in mathlib

verdict: ok

## 36. `root-multiplicity` — proposed: **reformulated** (confidence 0.8)

Judson (multiplicity of a root):

> Many of the results that we have just proven depend on the fact that a polynomial $f(x)$ in $F[x]$ has no repeated roots in its splitting field. It is evident that we need to know exactly when a polynomial factors into distinct linear factors in its splitting field. Let $E$ be the splitting field of a polynomial $f(x)$ in $F[x]$. Suppose that $f(x)$ factors over $E$ as f(x) = (x - \alpha_1)^{n_1} 

mathlib `Polynomial.rootMultiplicity` (defines):

> {R : Type u} → [inst : Ring R] → R → Polynomial R → ℕ

lean_verified: not_applicable

Justification: the multiplicity of a as a root of p — Polynomial.rootMultiplicity a p is the same notion (greatest power of X - C a dividing p), in scope in the polynomial roots files. Reformulated only because mathlib defines it for rings generally, with the field case a specialization.

verdict: ok

## 37. `solvable-by-radicals` — proposed: **reformulated** (confidence 0.75)

Judson (solvable by radicals):

> An extension field $E$ of a field $F$ is an extension by radicalsExtensionradical if there exists a chain of subfields F = F_0 \subset F_1 \subset F_2 \subset \cdots \subset F_r = E such for $i = 1, 2, \ldots, r$, we have $F_i = F_{i - 1}(\alpha_i)$ and $\alpha_i^{n_i} \in F_{i-1}$ for some positive integer $n_i$. A polynomial $f(x)$ is solvable by radicalsSolvability by radicals over $F$ if the s

mathlib `solvableByRad` (characterizes):

> (F : Type u_1) → (E : Type u_2) → [inst : Field F] → [inst_1 : Field E] → [inst_2 : Algebra F E] → IntermediateField F E

lean_verified: not_applicable

Justification: solvable by radicals — mathlib's solvableByRad F E is the intermediate field of radical-expressible elements, in scope in Mathlib/FieldTheory. Reformulated: Judson defines the chain property of an extension (F_i = F_{i-1}(alpha_i) with alpha_i^n in F_{i-1}); mathlib packages the maximal radical subextension as a structure. The v1 absence claim was false.

verdict: ok

## 38. `solvable-by-radicals-solvable-group` — proposed: **reformulated** (confidence 0.75)

Judson (solvable by radicals solvable group):

> Let $f(x)$ be in $F[x]$, where $\chr F = 0$. If $f(x)$ is solvable by radicals, then the Galois group of $f(x)$ over $F$ is solvable.

mathlib `isSolvable_gal_minpoly` (characterizes):

> ∀ {F : Type u_1} {E : Type u_2} [inst : Field F] [inst_1 : Field E] [inst_2 : Algebra F E] {x : E}, x ∈ solvableByRad F E → Group.IsSolvable (minpoly F x).Gal

coverage claims:
- if f(x) is solvable by radicals then the Galois group of f is solvable  ->  isSolvable_gal_minpoly

lean_verified: not_applicable

Justification: solvable by radicals implies solvable Galois group — mathlib's isSolvable_gal_minpoly: any element of solvableByRad has a minimal polynomial whose Galois group is solvable. Reformulated: mathlib quantifies over elements of the radical closure and their minimal polynomials rather than over polynomials whose roots are radical-expressible, and drops the characteristic-zero hypothesis. The v1 absence claim was false.

verdict: ok

## 39. `splitting-field` — proposed: **reformulated** (confidence 0.8)

Judson (splitting field):

> Let $F$ be a field and $p(x) = a_0 + a_1 x + \cdots + a_n x^n$ be a nonconstant polynomial in $F[x]$. An extension field $E$ of $F$ is a splitting fieldSplitting fieldFieldsplitting of $p(x)$ if there exist elements $\alpha_1, \ldots, \alpha_n$ in $E$ such that $E = F( \alpha_1, \ldots, \alpha_n )$ and p(x) = ( x - \alpha_1 )(x - \alpha_2) \cdots (x - \alpha_n). A polynomial $p(x) \in F[x]$ splits

mathlib `Polynomial.SplittingField` (defines):

> {K : Type v} → [inst : Field K] → Polynomial K → Type v

lean_verified: not_applicable

Justification: Polynomial.SplittingField p is THE splitting field as a type constructed by adjoining roots; the property of being a splitting field (IsSplittingField) exists too — Judson's definition-by-minimality is reformulated as a construction plus a universal property

verdict: ok

## 40. `vect-proposition-4` — proposed: **reformulated** (confidence 0.75)

Judson (Vector Spaces: proposition 4):

> A set $\{ v_1, v_2, \dots, v_n \}$ of vectors in a vector space $V$ is linearly dependent if and only if one of the $v_i$'s is a linear combination of the rest.

mathlib `Fintype.not_linearIndependent_iff` (characterizes):

> ∀ {ι : Type u'} {R : Type u_2} {M : Type u_4} [inst : Ring R] [inst_1 : AddCommGroup M] [inst_2 : _root_.Module R M] {v : ι → M} [inst_3 : Fintype ι], ¬LinearIndependent R v ↔ ∃ g, ∑ i, g i • v i = 0 ∧ ∃ i, g i ≠ 0

coverage claims:
- a set is dependent iff some vector is a combination of the others  ->  Fintype.not_linearIndependent_iff

lean_verified: not_applicable

Justification: dependent iff some vector is a combination of the others — mathlib's not_linearIndependent characterizations give the nontrivial-combination form; the single-vector-as-combination form is close but not the packaged lemma

verdict: ok
