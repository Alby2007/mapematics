# Alignment review sample — fields / linear algebra (Brief 6), reviewed by Claude

Reviewer: Claude Opus 5.5, a different model from the one that made the alignments (SWE-2.1 Max). Not a human review. Claims that a better declaration exists were checked against data/mathlib_fields1/nodes.full.jsonl.

alignment-sha256: 1a6e8e1687985392f6f2a0477be77b37ace2d0b42b28b07518b929a68553111d
seed: 20260614

40 alignments drawn by seeded random from the FINAL fields_v1 alignment,
stratified across labels and confidence buckets. `lean_verified` uses the
audited vocabulary (verified_full / verified_partial / not_formalised).
Result rows show the coverage claims. Fill in the `verdict:` line with
`ok`, `wrong`, or `unsure`.

## 1. `algebraic-closure` — proposed: **exact** (confidence 0.85)

Judson (algebraic closure):

> Let $E$ be a field extension of a field $F$. We define the algebraic closureAlgebraic closure of a field $F$ in $E$ to be the field consisting of all elements in $E$ that are algebraic over $F$. A field $F$ is algebraically closedFieldalgebraically closed if every nonconstant polynomial in $F[x]$ has a root in $F$.

mathlib `AlgebraicClosure` (defines):

> (k : Type u) → [Field k] → Type u

lean_verified: not_applicable

Justification: AlgebraicClosure k is the algebraic closure of k as a type — mathlib's definition packages existence into the type itself, matching Judson's notion exactly in content

verdict: wrong
note: Judson defines the algebraic closure of F *in E* (the elements of E algebraic over F), plus 'algebraically closed'. AlgebraicClosure k is the absolute closure. The relative notion is algebraicClosure (Mathlib/FieldTheory/AlgebraicClosure.lean, in the data); 'algebraically closed' is IsAlgClosed.

## 2. `algebraic-closure-existence` — proposed: **exact** (confidence 0.8)

Judson (algebraic closure existence):

> Every field $F$ has a unique algebraic closure.

mathlib `AlgebraicClosure` (characterizes):

> (k : Type u) → [Field k] → Type u

coverage claims:
- every field has an algebraic closure  ->  AlgebraicClosure
- it is unique up to isomorphism  ->  AlgebraicClosure

lean_verified: not_applicable

Justification: every field has an algebraic closure — mathlib's AlgebraicClosure k is the constructed type; uniqueness up to isomorphism is part of the bundled Judson statement and is covered by the algebraic closure's universal property

verdict: wrong
note: The uniqueness claim is mapped to the AlgebraicClosure construction, which doesn't state uniqueness. IsAlgClosure.equiv (in the data) is the uniqueness-up-to-isomorphism result.

## 3. `algebraic-element` — proposed: **exact** (confidence 0.85)

Judson (algebraic element):

> An element $\alpha$ in an extension field $E$ over $F$ is algebraic over $F$ if $f(\alpha)=0$ for some nonzero polynomial $f(x) \in F[x]$. An element in $E$ that is not algebraic over $F$ is transcendentalElementtranscendentalTranscendental element over $F$. An extension field $E$ of a field $F$ is an algebraic extensionAlgebraic extensionExtensionalgebraic of $F$ if every element in $E$ is algebr

mathlib `IsIntegral` (defines):

> (boundary node — no statement in scope)

lean_verified: not_applicable

Justification: alpha algebraic over F — a zero of a nonzero polynomial over F — is exactly IsIntegral F alpha for the algebra (the integral-element predicate), modulo the nonzero-polynomial phrasing mathlib makes precise

verdict: wrong
note: IsAlgebraic (boundary node in the data) is exactly 'root of a nonzero polynomial'. IsIntegral (monic polynomial) only coincides over a field, so at best reformulated.

## 4. `algebraic-elements-form-field` — proposed: **exact** (confidence 0.8)

Judson (algebraic elements form field):

> Let $E$ be an extension field of $F$. The set of elements in $E$ that are algebraic over $F$ form a field.

mathlib `Algebra.IsAlgebraic` (characterizes):

> (boundary node — no statement in scope)

coverage claims:
- the elements of E algebraic over F form a subfield  ->  Algebra.IsAlgebraic

lean_verified: not_applicable

Justification: algebraic elements over F form a subfield of E — mathlib: the algebraic closure of F in E is a subalgebra/intermediate field by the IsAlgebraic algebra machinery (boundary-class realization)

verdict: wrong
note: Algebra.IsAlgebraic is the predicate that a whole extension is algebraic, not the statement that the algebraic elements form a subfield. algebraicClosure F E (in the data) is that subfield.

## 5. `algebraic-extension` — proposed: **exact** (confidence 0.85)

Judson (algebraic extension):

> An element $\alpha$ in an extension field $E$ over $F$ is algebraic over $F$ if $f(\alpha)=0$ for some nonzero polynomial $f(x) \in F[x]$. An element in $E$ that is not algebraic over $F$ is transcendentalElementtranscendentalTranscendental element over $F$. An extension field $E$ of a field $F$ is an algebraic extensionAlgebraic extensionExtensionalgebraic of $F$ if every element in $E$ is algebr

mathlib `Algebra.IsAlgebraic` (defines):

> (boundary node — no statement in scope)

lean_verified: not_applicable

Justification: an extension in which every element is algebraic is exactly the class Algebra.IsAlgebraic F E

verdict: ok

## 6. `degree-bounded-by-group-order` — proposed: **exact** (confidence 0.8)

Judson (degree bounded by group order):

> Let $G$ be a finite group of automorphisms of $E$ and let $F = E_G$. Then $[E:F] \leq |G|$.

mathlib `IsGalois.card_fixingSubgroup_eq_finrank` (characterizes):

> ∀ {F : Type u_1} [inst : Field F] {E : Type u_2} [inst_1 : Field E] [inst_2 : Algebra F E] (K : IntermediateField F E) [FiniteDimensional F E] [IsGalois F E], Nat.card ↥K.fixingSubgroup = Module.finrank (↥K) E

coverage claims:
- for the fixed field of a finite group G, [E:F] <= |G|  ->  IsGalois.card_fixingSubgroup_eq_finrank

lean_verified: not_applicable

Justification: [E:F] <= |G| for the fixed field of a finite group — mathlib's linear independence of characters machinery gives the degree/group-order relations

verdict: wrong
note: Wrong lemma: IsGalois.card_fixingSubgroup_eq_finrank is a Galois-case equality. The exact match, FixedPoints.finrank_le_card (Mathlib/FieldTheory/Fixed.lean), is in the data.

## 7. `finite-extensions-algebraic` — proposed: **exact** (confidence 0.85)

Judson (finite extensions algebraic):

> Every finite extension field $E$ of a field $F$ is an algebraic extension.

mathlib `IsAlgebraic.of_finite` (characterizes):

> (boundary node — no statement in scope)

coverage claims:
- every finite extension is algebraic  ->  IsAlgebraic.of_finite

lean_verified: verified_full

```lean
set_option maxHeartbeats 800000 in
theorem check_finite_extensions_algebraic  (F E : Type*) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] :
    Algebra.IsAlgebraic F E := by
  exact?
```

Justification: finite-dimensional extensions are algebraic — IsAlgebraic.of_finite (boundary node: finite-dimensional algebras are algebraic)

verdict: ok

## 8. `finite-extensions-simple` — proposed: **exact** (confidence 0.8)

Judson (finite extensions simple):

> Every finite extension $E$ of a finite field $F$ is a simple extension of $F$.

mathlib `Field.exists_primitive_element_of_finite_bot` (characterizes):

> ∀ (F : Type u_1) [inst : Field F] (E : Type u_2) [inst_1 : Field E] [inst_2 : Algebra F E] [Finite F] [FiniteDimensional F E], ∃ α, F⟮α⟯ = ⊤

coverage claims:
- every finite extension of a finite field is simple  ->  Field.exists_primitive_element_of_finite_bot

lean_verified: not_applicable

Justification: finite extensions of finite fields are simple — special case of the primitive element theorem (finite fields are perfect); mathlib's primitive element machinery covers it

verdict: ok

## 9. `finite-field-characteristic` — proposed: **exact** (confidence 0.85)

Judson (finite field characteristic):

> If $F$ is a finite field, then the characteristic of $F$ is $p$, where $p$ is prime.

mathlib `CharP.char_is_prime` (characterizes):

> (boundary node — no statement in scope)

coverage claims:
- a finite field has prime characteristic p  ->  CharP.char_is_prime

lean_verified: not_applicable

Justification: a finite field has prime characteristic — CharP.char_is_prime gives primality of the characteristic for fields; finiteness forces the positive-characteristic case (boundary node)

verdict: ok

## 10. `finite-field-existence-uniqueness` — proposed: **exact** (confidence 0.85)

Judson (finite field existence uniqueness):

> For every prime $p$ and every positive integer $n$, there exists a finite field $F$ with $p^n$ elements. Furthermore, any field of order $p^n$ is isomorphic to the splitting field of $x^{p^n} -x$ over ${\mathbb Z}_p$.

mathlib `GaloisField` (characterizes):

> (p : ℕ) → [Fact (Nat.Prime p)] → ℕ → Type

mathlib `FiniteField.isSplittingField_of_card_eq` (characterizes):

> ∀ (p : ℕ) [h_prime : Fact (Nat.Prime p)] (n : ℕ) {K : Type u_1} [inst : Field K] [inst_1 : Fintype K] [inst_2 : Algebra (ZMod p) K], Fintype.card K = p ^ n → Polynomial.IsSplittingField (ZMod p) K (Polynomial.X ^ p ^ n - Polynomial.X)

coverage claims:
- a field of order p^n exists for every prime p and n  ->  GaloisField
- any field of order p^n is the splitting field of x^(p^n) - x over Z_p  ->  FiniteField.isSplittingField_of_card_eq

lean_verified: not_formalised

Justification: existence and uniqueness of GF(p^n) as the splitting field of x^(p^n) - x — GaloisField constructs it; the splitting-field characterization is FiniteField.isSplittingField machinery

verdict: ok

## 11. `finite-field-galois-group-cyclic` — proposed: **exact** (confidence 0.8)

Judson (finite field galois group cyclic):

> Let $F$ be a finite field with a finite extension $E$ such that $[E:F]=k$. Then $G(E/F)$ is cyclic of order $k$.

mathlib `FiniteField.instIsCyclicAlgEquivOfFinite` (characterizes):

> ∀ (K : Type u_4) (L : Type u_5) [Finite L] [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L], IsCyclic Gal(L/K)

coverage claims:
- the Galois group of a finite-field extension is cyclic of order k  ->  FiniteField.instIsCyclicAlgEquivOfFinite

lean_verified: verified_partial

```lean
set_option maxHeartbeats 800000 in
theorem check_finite_field_galois_group_cyclic  (K L : Type*) [Field K] [Field L] [Algebra K L] [Finite L] :
    IsCyclic Gal(L/K) := by
  exact?
```

Justification: the Galois group of a finite-field extension is cyclic (generated by Frobenius) — mathlib's cyclic-automorphism instance for finite fields

verdict: wrong
note: 'cyclic of order k': the order claim has no realization and Lean is verified_partial, so by the coverage rule the label should be partial.

## 12. `finite-field-order` — proposed: **exact** (confidence 0.85)

Judson (finite field order):

> If $F$ is a finite field of characteristic $p$, then the order of $F$ is $p^n$ for some $n \in {\mathbb N}$.

mathlib `FiniteField.card` (characterizes):

> ∀ (K : Type u_1) [inst : Field K] [inst_1 : Fintype K] (p : ℕ) [CharP K p], ∃ n, Nat.Prime p ∧ Fintype.card K = p ^ ↑n

coverage claims:
- a finite field of characteristic p has order p^n  ->  FiniteField.card

lean_verified: verified_full

```lean
import Mathlib

-- Judson (finite field order): If $F$ is a finite field of characteristic $p$, then the order of $F$ is $p^n$ for some $n \in {\mathbb N}$.

-- witness check (exact)
theorem check_finite_field_order_witness  (K : Type*) [Field K] [Fintype K] (p : ℕ) [CharP K p] :
    ∃ n : ℕ+, Nat.Prime p ∧ Fintype.card K = p ^ (n : ℕ) := by
  exact FiniteField.card K p
```

Justification: a finite field of characteristic p has order p^n — FiniteField.card / card' exactly: cardinality equals p raised to the finrank over the prime subfield

verdict: ok
note: Witness check is faithful.

## 13. `finite-field-units-cyclic` — proposed: **exact** (confidence 0.85)

Judson (finite field units cyclic):

> The multiplicative group of all nonzero elements of a finite field is cyclic.

mathlib `instIsCyclicUnitsOfFinite` (characterizes):

> (boundary node — no statement in scope)

coverage claims:
- the multiplicative group of a finite field is cyclic  ->  instIsCyclicUnitsOfFinite

lean_verified: not_applicable

Justification: the multiplicative group of a finite field is cyclic — the same instance instantiated at the full unit group

verdict: ok
note: Note: this is a key group/field correspondence, yet it's missing from the correspondence ranking (instance-shaped types aren't detected).

## 14. `fixed-set-is-subfield` — proposed: **exact** (confidence 0.85)

Judson (fixed set is subfield):

> Let $\{\sigma_i: i \in I \}$ be a collection of automorphisms of a field $F$. Then $F_{\{\sigma_i \}}$ field fixed by the automorphism $\sigma_i$ F_{\{\sigma_i \}} = \{ a \in F: \sigma_i(a) = a \text{ for all } \sigma_i \} is a subfield of $F$.

mathlib `IntermediateField.fixedField` (characterizes):

> {F : Type u_1} → [inst : Field F] → {E : Type u_2} → [inst_1 : Field E] → [inst_2 : Algebra F E] → Subgroup Gal(E/F) → IntermediateField F E

coverage claims:
- the fixed set of a collection of automorphisms is a subfield  ->  IntermediateField.fixedField

lean_verified: not_applicable

Justification: the fixed set of automorphisms is a subfield — mathlib's fixedField IS an intermediate field by construction

verdict: ok

## 15. `formal-derivative` — proposed: **exact** (confidence 0.9)

Judson (formal derivative of a polynomial):

> Fortunately, we have an easy test to determine the separability of any polynomial. Let f(x) = a_0 + a_1 x + \cdots + a_n x^n be any polynomial in $F[x]$. Define the derivativeDerivative of $f(x)$ to be f'(x) = a_1 + 2 a_2 x + \cdots + n a_n x^{n - 1}.

mathlib `Polynomial.derivative` (defines):

> (boundary node — no statement in scope)

lean_verified: not_applicable

Justification: the formal derivative is Polynomial.derivative — boundary node in this extraction, but the definition itself is in scope transitively

verdict: ok

## 16. `freshmans-dream` — proposed: **exact** (confidence 0.85)

Judson (freshmans dream):

> Let $p$ be prime and $D$ be an integral domain of characteristic $p$. Then a^{p^n} + b^{p^n} = (a + b)^{p^n} for all positive integers $n$.

mathlib `iterateFrobenius_add_apply` (characterizes):

> (boundary node — no statement in scope)

coverage claims:
- in characteristic p, (a+b)^(p^n) = a^(p^n) + b^(p^n)  ->  iterateFrobenius_add_apply

lean_verified: verified_full

```lean
set_option maxHeartbeats 800000 in
theorem check_freshmans_dream  {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p] (n : ℕ) (a b : R) :
    (a + b) ^ p ^ n = a ^ p ^ n + b ^ p ^ n := by
  exact?
```

Justification: (a+b)^(p^n) = a^(p^n) + b^(p^n) in characteristic p — mathlib: the Frobenius iterate is additive because it is a ring homomorphism (iterateFrobenius_add_apply or the frobeniusAlgHom map_add)

verdict: ok

## 17. `fundamental-theorem-of-field-theory` — proposed: **exact** (confidence 0.85)

Judson (fundamental theorem of field theory):

> Let $F$ be a field and let $p(x)$ be a nonconstant polynomial in $F[x]$. Then there exists an extension field $E$ of $F$ and an element $\alpha \in E$ such that $p(\alpha) = 0$.

mathlib `AdjoinRoot.instField` (characterizes):

> (boundary node — no statement in scope)

mathlib `AdjoinRoot.root` (characterizes):

> (boundary node — no statement in scope)

coverage claims:
- for irreducible p there is an extension field in which p has a root  ->  AdjoinRoot.instField
- the extension can be taken as the quotient F[x]/<p>  ->  AdjoinRoot.root

lean_verified: not_formalised

Justification: for irreducible p, AdjoinRoot p (F[x]/<p>) is a field (instField) in which AdjoinRoot.root is a zero of p — exactly Kronecker's construction; mathlib packages the extension as the quotient type directly

verdict: wrong
note: The coverage note restates Judson's claim as 'for irreducible p', but Judson's theorem is for any nonconstant p. AdjoinRoot.instField needs irreducibility, so the realization covers a narrower statement.

## 18. `galois-group-order-equals-degree` — proposed: **exact** (confidence 0.9)

Judson (galois group order equals degree):

> Let $f(x)$ be a polynomial in $F[x]$ and suppose that $E$ is the splitting field for $f(x)$ over $F$. If $f(x)$ has no repeated roots, then |G(E/F)| = [E:F].

mathlib `IsGalois.card_aut_eq_finrank` (defines):

> ∀ (F : Type u_1) [inst : Field F] (E : Type u_2) [inst_1 : Field E] [inst_2 : Algebra F E] [FiniteDimensional F E] [IsGalois F E], Nat.card Gal(E/F) = Module.finrank F E

coverage claims:
- for the splitting field of a separable polynomial, |G(E/F)| = [E:F]  ->  IsGalois.card_aut_eq_finrank

lean_verified: verified_full

```lean
set_option maxHeartbeats 800000 in
theorem check_galois_group_order_equals_degree  (F E : Type*) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] :
    Nat.card Gal(E/F) = Module.finrank F E := by
  exact?
```

Justification: |G(E/F)| = [E:F] for Galois extensions — exactly IsGalois.card_aut_eq_finrank

verdict: ok
note: But the Lean check assumes IsGalois instead of Judson's 'splitting field of a polynomial with no repeated roots'. IsGalois.of_separable_splitting_field bridges them; without it, verified_full overclaims, and the hypothesis audit should have flagged this.

## 19. `module-over-ring` — proposed: **exact** (confidence 0.9)

Judson (module over a ring):

> What happens if we try to do linear algebra over a ring that is not also a field? The object that resembles a vector space, but with this one distinction, is known as a module. You can build one easily with a construction like ZZ^3. Evaluate the following to create a module and a submodule.

mathlib `Module` (defines):

> (boundary node — no statement in scope)

lean_verified: not_applicable

Justification: Judson's module over a ring is exactly mathlib's Module R M — the rare case where the typeclass-generality matches the textbook exactly

verdict: ok

## 20. `normal-extension` — proposed: **exact** (confidence 0.85)

Judson (normal extension):

> Let $E$ be an algebraic extension of $F$. If every irreducible polynomial in $F[x]$ with a root in $E$ has all of its roots in $E$, then $E$ is called a normal extensionExtensionnormalNormal extension of $F$; that is, every irreducible polynomial in $F[x]$ containing a root in $E$ is the product of linear factors in $E[x]$.

mathlib `Normal` (defines):

> (F : Type u_1) → (K : Type u_2) → [inst : Field F] → [inst_1 : Field K] → [Algebra F K] → Prop

lean_verified: not_applicable

Justification: mathlib's Normal F E class (every minimal polynomial of an element of E splits in E) is exactly Judson's normal extension

verdict: ok

## 21. `primitive-element-theorem` — proposed: **exact** (confidence 0.9)

Judson (primitive element theorem):

> Let $E$ be a finite separable extension of a field $F$. Then there exists an $\alpha \in E$ such that $E=F( \alpha )$.

mathlib `Field.exists_primitive_element` (defines):

> ∀ (F : Type u_1) (E : Type u_2) [inst : Field F] [inst_1 : Field E] [inst_2 : Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E], ∃ α, F⟮α⟯ = ⊤

coverage claims:
- every finite separable extension is simple  ->  Field.exists_primitive_element

lean_verified: verified_full

```lean
set_option maxHeartbeats 800000 in
theorem check_primitive_element_theorem  (F E : Type*) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E] :
    ∃ α : E, IntermediateField.adjoin F {α} = ⊤ := by
  exact?
```

Justification: finite separable extensions are simple — exactly Field.exists_primitive_element

verdict: ok

## 22. `spanning-independence-comparison` — proposed: **exact** (confidence 0.8)

Judson (spanning independence comparison):

> Suppose that a vector space $V$ is spanned by $n$ vectors. If $m \gt n$, then any set of $m$ vectors in $V$ must be linearly dependent.

mathlib `Basis.card_le_card_of_linearIndependent_aux` (characterizes):

> ∀ {R : Type u_2} [inst : Semiring R] [StrongRankCondition R] (n : ℕ) {m : ℕ} (v : Fin m → Fin n → R), LinearIndependent R v → m ≤ n

coverage claims:
- if n vectors span V, any m > n vectors are linearly dependent  ->  Basis.card_le_card_of_linearIndependent_aux

lean_verified: not_applicable

Justification: n spanning vectors bound the size of any independent set — mathlib's basis cardinality comparison lemmas; the exact finite form exists in the Dimension files

verdict: wrong
note: Basis.card_le_card_of_linearIndependent_aux is an auxiliary lemma about coordinate vectors in R^n. linearIndependent_le_span (in the data) is the general statement.

## 23. `linearly-independent` — proposed: **more_general** (confidence 0.9)

Judson (linearly independent set):

> Let $S = \{v_1, v_2, \ldots, v_n\}$ be a set of vectors in a vector space $V$. If there exist scalars $\alpha_1, \alpha_2 \ldots \alpha_n \in F$ such that not all of the $\alpha_i$'s are zero and \alpha_1 v_1 + \alpha_2 v_2 + \cdots + \alpha_n v_n = {\mathbf 0 }, then $S$ is said to be Linear dependencelinearly dependent. If the set $S$ is not linearly dependent, then it is said to be Linear indep

mathlib `LinearIndependent` (defines):

> {ι : Type u'} → (R : Type u_2) → {M : Type u_4} → (ι → M) → [inst : Semiring R] → [inst_1 : AddCommMonoid M] → [_root_.Module R M] → Prop

typeclass_general: true

lean_verified: not_applicable

Justification: LinearIndependent R v is exactly independence of the family v, for modules over any semiring — strictly more general than Judson's field-scoped definition

verdict: ok

## 24. `vector-space` — proposed: **more_general** (confidence 0.9)

Judson (vector space):

> A vector spaceVector spacedefinition of $V$ over a field $F$ is an abelian group with a scalar productScalar product $\alpha \cdot v$ or $\alpha v$ defined for all $\alpha \in F$ and all $v \in V$ satisfying the following axioms. $\alpha(\beta v) =(\alpha \beta)v$; $(\alpha + \beta)v =\alpha v + \beta v$; $\alpha(u + v) = \alpha u + \alpha v$; $1v=v$; where $\alpha, \beta \in F$ and $u, v \in V$.

mathlib `Module` (characterizes):

> (boundary node — no statement in scope)

typeclass_general: true

lean_verified: not_applicable

Justification: a vector space over F is exactly a module over the field F; mathlib has no separate VectorSpace structure — Module over a division ring/field is the realization, strictly more general (any semiring of scalars)

verdict: ok

## 25. `bch-bound` — proposed: **none** (confidence 0.9)

Judson (bch bound):

> Let $C = \langle g(t) \rangle$ be a cyclic code in $R_n$ and suppose that $\omega$ is a primitive $n$th root of unity over ${\mathbb Z}_2$. If $s$ consecutive powers of $\omega$ are roots of $g(x)$, then the minimum distance of $C$ is at least $s + 1$.

mathlib: *(no realization — labelled none)*

lean_verified: not_applicable

Justification: the BCH minimum-distance bound — coding theory outside mathlib scope

verdict: ok

## 26. `cyclic-code` — proposed: **none** (confidence 0.9)

Judson (cyclic code):

> We are interested in a class of codes known as Codecycliccyclic codes. Let $\phi: {\mathbb Z}_2^k \rightarrow {\mathbb Z}_2^n$ be a binary $(n,k)$-block code. Then $\phi$ is a cyclic code if for every codeword $(a_1, a_2, \ldots, a_n )$, the cyclically shifted $n$-tuple $(a_n, a_1, a_2, \ldots, a_{n - 1} )$ is also a codeword. Cyclic codes are particularly easy to implement on a computer using shi

mathlib: *(no realization — labelled none)*

lean_verified: not_applicable

Justification: coding theory is outside mathlib's algebra scope entirely; no realization

verdict: ok

## 27. `fields-example-cube-root-not-splitting` — proposed: **none** (confidence 0.6)

Judson (Fields: example 11):

> Let $p(x) = x^3 - 3$ be in ${\mathbb Q}[x]$. Then $p(x)$ has a root in the field ${\mathbb Q}( \sqrt[3]{3}\, )$. However, this field is not a splitting field for $p(x)$ since the complex cube roots of $3$, \frac{ -\sqrt[3]{3} \pm (\sqrt[6]{3}\, )^5 i }{2}, are not in ${\mathbb Q}( \sqrt[3]{3}\, )$.

mathlib: *(no realization — labelled none)*

lean_verified: not_applicable

Justification: worked example instantiating definitions; mathlib has no worked-example registry to align it to

verdict: ok

## 28. `fields-example-isomorph` — proposed: **none** (confidence 0.6)

Judson (Fields: example 7):

> Since $x^2 + 1$ is irreducible over ${\mathbb R}$, $\langle x^2 + 1 \rangle$ is a maximal ideal in ${\mathbb R}[x]$. So $E = {\mathbb R}[x]/\langle x^2 + 1 \rangle$ is a field extension of ${\mathbb R}$ that contains a root of $x^2 + 1$. Let $\alpha = x + \langle x^2 + 1 \rangle$. We can identify $E$ with the complex numbers. By the referenced result, $E$ is isomorphic to ${\mathbb R}( \alpha ) = 

mathlib: *(no realization — labelled none)*

lean_verified: not_applicable

Justification: worked example instantiating definitions; mathlib has no worked-example registry to align it to

verdict: ok

## 29. `galois-example-field-lattice` — proposed: **none** (confidence 0.6)

Judson (Galois Theory: example 6):

> In the referenced result we examined the automorphisms of ${\mathbb Q}( \sqrt{3}, \sqrt{5}\, )$ fixing ${\mathbb Q}$. the referenced result compares the lattice of field extensions of ${\mathbb Q}$ with the lattice of subgroups of $G( {\mathbb Q}( \sqrt{3}, \sqrt{5}\, ) /{\mathbb Q})$. The Fundamental Theorem of Galois Theory tells us what the relationship is between the two lattices.

mathlib: *(no realization — labelled none)*

lean_verified: not_applicable

Justification: worked example instantiating definitions; mathlib has no worked-example registry to align it to

verdict: ok

## 30. `vect-example-space-cont-func` — proposed: **none** (confidence 0.6)

Judson (Vector Spaces: example 3):

> The set of all continuous real-valued functions on a closed interval $[a,b]$ is a vector space over ${\mathbb R}$. If $f(x)$ and $g(x)$ are continuous on $[a, b]$, then $(f+g)(x)$ is defined to be $f(x) + g(x)$. Scalar multiplication is defined by $(\alpha f)(x) = \alpha f(x)$ for $\alpha \in {\mathbb R}$. For example, if $f(x) = \sin x$ and $g(x)= x^2$, then $(2f + 5g)(x) =2 \sin x + 5 x^2$.

mathlib: *(no realization — labelled none)*

lean_verified: not_applicable

Justification: worked example instantiating definitions; mathlib has no worked-example registry to align it to

verdict: ok

## 31. `dimension-characterizations` — proposed: **partial** (confidence 0.75)

Judson (dimension characterizations):

> Let $V$ be a vector space of dimension $n$. If $S = \{v_1, \ldots, v_n \}$ is a set of linearly independent vectors for $V$, then $S$ is a basis for $V$. If $S = \{v_1, \ldots, v_n \}$ spans $V$, then $S$ is a basis for $V$. If $S = \{v_1, \ldots, v_k \}$ is a set of linearly independent vectors for $V$ with $k \lt n$, then there exist vectors $v_{k + 1}, \ldots, v_n$ such that \{v_1, \ldots, v_k,

mathlib `Module.finrank` (characterizes):

> (R : Type u_1) → (M : Type u_2) → [inst : Semiring R] → [inst_1 : AddCommMonoid M] → [_root_.Module R M] → ℕ

coverage claims:
- n linearly independent vectors in an n-dimensional space form a basis  ->  Module.finrank
- n spanning vectors in an n-dimensional space form a basis  ->  Module.finrank
- any linearly independent set extends to a basis  ->  —

lean_verified: not_applicable

Justification: three bundled claims: n independent vectors form a basis, n spanning vectors form a basis, independent sets extend to bases. mathlib has linearIndependent_of_independent (first two close to basis criteria) and exists_finset_linearIndependent... for extension; the extension claim is the one most clearly present (basis extension theorems), the exact dim-n forms are scattered

verdict: wrong
note: Label partial is right, but both covered claims are mapped to the bare definition Module.finrank, which doesn't state either. Result claims need lemmas (rule A2).

## 32. `finite-extension-characterizations` — proposed: **partial** (confidence 0.75)

Judson (finite extension characterizations):

> Let $E$ be a field extension of $F$. Then the following statements are equivalent. $E$ is a finite extension of $F$. There exists a finite number of algebraic elements $\alpha_1, \ldots, \alpha_n \in E$ such that $E = F(\alpha_1, \ldots, \alpha_n)$. There exists a sequence of fields E = F(\alpha_1, \ldots, \alpha_n) \supset F(\alpha_1, \ldots, \alpha_{n-1} ) \supset \cdots \supset F( \alpha_1 ) \s

mathlib `IsAlgebraic.of_finite` (characterizes):

> (boundary node — no statement in scope)

mathlib `IntermediateField.adjoin.finrank` (characterizes):

> ∀ {K : Type u} [inst : Field K] {L : Type u_3} [inst_1 : Field L] [inst_2 : Algebra K L] {x : L}, IsIntegral K x → Module.finrank K ↥K⟮x⟯ = (minpoly K x).natDegree

coverage claims:
- finite iff finitely generated by algebraic elements  ->  IsAlgebraic.of_finite
- iff a tower of simple algebraic extensions  ->  —

lean_verified: not_applicable

Justification: three-way equivalence: finite iff finitely generated by algebraics iff tower of simple algebraics. mathlib has both directions essentially (finite dimensional implies algebraic; finitely generated algebraic extensions are finite) but not as one packaged iff-chain

verdict: ok
note: Correctly partial; coverage of the first claim is loose.

## 33. `field-isomorphism-extension-lemma` — proposed: **reformulated** (confidence 0.75)

Judson (field isomorphism extension lemma):

> Let $\phi: E \rightarrow F$ be an isomorphism of fields. Let $K$ be an extension field of $E$ and $\alpha \in K$ be algebraic over $E$ with minimal polynomial $p(x)$. Suppose that $L$ is an extension field of $F$ such that $\beta$ is root of the polynomial in $F[x]$ obtained from $p(x)$ under the image of $\phi$. Then $\phi$ extends to a unique isomorphism $\overline{\phi}: E( \alpha ) \rightarrow

mathlib `AdjoinRoot.algEquivOfEq` (characterizes):

> (boundary node — no statement in scope)

coverage claims:
- a field isomorphism extends to simple algebraic extensions, root to root  ->  AdjoinRoot.algEquivOfEq

lean_verified: not_formalised

Justification: extending a field isomorphism to simple algebraic extensions root-by-root — mathlib has the adjoin-root equivalences and the algHom extension machinery; the exact one-root-at-a-time isomorphism extension is scattered across IsGalois/AdjoinRoot files rather than one lemma

verdict: wrong
note: AdjoinRoot.algEquivOfEq is an equivalence between AdjoinRoot of equal polynomials, not the isomorphism extension lemma. minpoly.algEquiv / IntermediateField.algHomAdjoinIntegralEquiv (in the data) are much closer.

## 34. `fields-corollary-algebraic-numbers-field` — proposed: **reformulated** (confidence 0.75)

Judson (Fields: corollary 3):

> The set of all algebraic numbers forms a field; that is, the set of all complex numbers that are algebraic over ${\mathbb Q}$ makes up a field.

mathlib `Algebra.IsAlgebraic` (characterizes):

> (boundary node — no statement in scope)

coverage claims:
- the algebraic numbers form a field  ->  Algebra.IsAlgebraic

lean_verified: not_applicable

Justification: algebraic numbers form a field — a specialization of the algebraic-elements theorem to Q in C; mathlib has no standalone algebraic-numbers type in scope, so this is the specialization of the general result

verdict: wrong
note: Same mistake as item 4: Algebra.IsAlgebraic is not 'the algebraic elements form a field'. algebraicClosure is.

## 35. `finite-extension` — proposed: **reformulated** (confidence 0.8)

Judson (finite extension):

> If an extension field $E$ of a field $F$ is a finite dimensional vector space over $F$ of dimension $n$, then we say that $E$ is a Extensionfinitefinite extension of degree $n$ over $F$. We write [E:F]= n. to indicate the dimension of $E$ over $F$. $[E:F]$ dimension of a field extension of $E$ over $F$

mathlib `Module.finrank` (characterizes):

> (R : Type u_1) → (M : Type u_2) → [inst : Semiring R] → [inst_1 : AddCommMonoid M] → [_root_.Module R M] → ℕ

lean_verified: not_applicable

Justification: a finite extension is one with finite finrank over the base; mathlib uses the FiniteDimensional typeclass and [E:F] is Module.finrank F E — the degree is a defined function but 'finite extension' is a typeclass, not a definition

verdict: ok
note: FiniteDimensional would be slightly more precise.

## 36. `linear-combination` — proposed: **reformulated** (confidence 0.8)

Judson (linear combination):

> Let $V$ be any vector space over a field $F$ and suppose that $v_1, v_2, \ldots, v_n$ are vectors in $V$ and $\alpha_1, \alpha_2, \ldots, \alpha_n$ are scalars in $F$. Any vector $w$ in $V$ of the form w = \sum_{i=1}^n \alpha_i v_i = \alpha_1 v_1 + \alpha_2 v_2 + \cdots + \alpha_n v_n is called a linear combinationLinear combination of the vectors $v_1, v_2, \ldots, v_n$. The spanning setSpanning 

mathlib `Finsupp.linearCombination` (characterizes):

> {α : Type u_1} → {M : Type u_2} → (R : Type u_3) → [inst : Semiring R] → [inst_1 : AddCommMonoid M] → [inst_2 : _root_.Module R M] → (α → M) → (α →₀ R) →ₗ[R] M

lean_verified: not_applicable

Justification: mathlib reformulates linear combinations as finitely-supported coefficient functions with Finsupp.linearCombination; the finite-sum form is a theorem about it, not the definition

verdict: ok

## 37. `separable-derivative-test` — proposed: **reformulated** (confidence 0.85)

Judson (separable derivative test):

> Let $F$ be a field and $f(x) \in F[x]$. Then $f(x)$ is separable if and only if $f(x)$ and $f'(x)$ are relatively prime.

mathlib `Polynomial.separable_def` (characterizes):

> ∀ {R : Type u} [inst : CommSemiring R] (f : Polynomial R), f.Separable ↔ IsCoprime f (Polynomial.derivative f)

coverage claims:
- f is separable iff f and its derivative are relatively prime  ->  Polynomial.separable_def

lean_verified: verified_full

```lean
set_option maxHeartbeats 800000 in
theorem check_separable_derivative_test  {F : Type*} [Field F] (f : Polynomial F) :
    f.Separable ↔ IsCoprime f (Polynomial.derivative f) := by
  exact?
```

Justification: f separable iff coprime to its derivative — in mathlib this IS the definition of separable (Polynomial.separable_def: Separable f ↔ IsCoprime f (derivative f)); Judson's theorem direction is reversed, since he defines separable by distinct roots and proves the coprime criterion

verdict: ok
note: Excellent note on the definition direction reversing.

## 38. `spanning-set` — proposed: **reformulated** (confidence 0.85)

Judson (spanning set):

> Let $V$ be any vector space over a field $F$ and suppose that $v_1, v_2, \ldots, v_n$ are vectors in $V$ and $\alpha_1, \alpha_2, \ldots, \alpha_n$ are scalars in $F$. Any vector $w$ in $V$ of the form w = \sum_{i=1}^n \alpha_i v_i = \alpha_1 v_1 + \alpha_2 v_2 + \cdots + \alpha_n v_n is called a linear combinationLinear combination of the vectors $v_1, v_2, \ldots, v_n$. The spanning setSpanning 

mathlib `Submodule.span` (defines):

> (R : Type u_1) → {M : Type u_2} → [inst : Semiring R] → [inst_1 : AddCommMonoid M] → [inst_2 : _root_.Module R M] → Set M → Submodule R M

lean_verified: not_applicable

Justification: mathlib's primitive is the span operator (smallest submodule containing the set); 'S spans V' is the proposition Submodule.span R s = top, not a defined term

verdict: ok

## 39. `transcendental-element` — proposed: **reformulated** (confidence 0.75)

Judson (transcendental element):

> An element $\alpha$ in an extension field $E$ over $F$ is algebraic over $F$ if $f(\alpha)=0$ for some nonzero polynomial $f(x) \in F[x]$. An element in $E$ that is not algebraic over $F$ is transcendentalElementtranscendentalTranscendental element over $F$. An extension field $E$ of a field $F$ is an algebraic extensionAlgebraic extensionExtensionalgebraic of $F$ if every element in $E$ is algebr

mathlib `IsIntegral` (characterizes):

> (boundary node — no statement in scope)

lean_verified: not_applicable

Justification: transcendental is the negation of algebraic; mathlib has no separate transcendence predicate in scope — it is the failure of IsIntegral

verdict: wrong
note: False absence claim: Transcendental is in the data (boundary node, Mathlib/RingTheory/Algebraic/Defs.lean).

## 40. `vect-proposition-3` — proposed: **reformulated** (confidence 0.8)

Judson (Vector Spaces: proposition 3):

> Let $\{ v_1, v_2, \ldots, v_n \}$ be a set of linearly independent vectors in a vector space. Suppose that v = \alpha_1 v_1 + \alpha_2 v_2 + \cdots + \alpha_n v_n = \beta_1 v_1 + \beta_2 v_2 + \cdots + \beta_n v_n. Then $\alpha_1 = \beta_1, \alpha_2 = \beta_2, \ldots, \alpha_n = \beta_n$.

mathlib `LinearIndependent` (characterizes):

> {ι : Type u'} → (R : Type u_2) → {M : Type u_4} → (ι → M) → [inst : Semiring R] → [inst_1 : AddCommMonoid M] → [_root_.Module R M] → Prop

coverage claims:
- coefficients in a linear combination of independent vectors are unique  ->  LinearIndependent

lean_verified: not_applicable

Justification: uniqueness of coefficients for independent vectors is mathlib's LinearIndependent characterization via injective repr/linear combinations — reformulated through the Finsupp machinery

verdict: ok
