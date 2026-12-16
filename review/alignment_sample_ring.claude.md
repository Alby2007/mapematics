# Alignment review sample — ring theory (Brief 4), reviewed by Claude

Reviewer: Claude Opus 5.5, a different model from the one that made the alignments (SWE-2.1 Max). Not a human review. Every 'a better declaration exists' claim was checked against data/mathlib_rings3/nodes.full.jsonl.

alignment-sha256: 0d3cfaf3acec59b74535d6662db13ffed1422ee6efee0f265e51eb1e8992c0d9
seed: 20250615

40 alignments drawn by seeded random from the FINAL ring-theory alignment,
stratified across labels and confidence buckets. `lean_verified` shows
the exact? status and the Lean statement where one exists. Fill in the `verdict:` line with `ok`,
`wrong`, or `unsure`.

## 1. `commutative-ring` — proposed: **exact** (confidence 0.95)

Judson (commutative ring):

> If there is an element $1 \in R$ such that $1 \neq 0$ and $1a = a1 = a$ for each element $a \in R$, we say that $R$ is a ring with unityRingwith unity or Ringwith identityidentity. A ring $R$ for which $ab = ba$ for all $a, b$ in $R$ is called a RingcommutativeCommutative ringscommutative ring. A commutative ring $R$ with identity is called an integral domainIntegral domain if, for every $a, b \in

mathlib `CommRing` (defines):

> Type u → Type u

lean_verified: not_applicable

Justification: CommRing is exactly a commutative ring with identity

verdict: wrong
note: Judson's rings don't require a unity (see item 40, where the agent says so itself). Judson's commutative ring is NonUnitalCommRing (in the data); CommRing adds a 1, so this is more_specific, not exact. The justification even says 'with identity', which Judson's definition doesn't.


## 2. `cyclotomic-polynomial` — proposed: **exact** (confidence 0.85)

Judson (cyclotomic polynomial):

> The polynomial \Phi_p(x) = \frac{x^p - 1}{x - 1} = x^{p - 1} + x^{p - 2} + \cdots + x + 1 for $p$ prime is called the cyclotomic polynomial. Show that $\Phi_p(x)$ is irreducible over ${\mathbb Q}$ for any prime $p$.

mathlib `Polynomial.cyclotomic` (defines):

> ℕ → (R : Type u_1) → [inst : Ring R] → Polynomial R

lean_verified: not_applicable

Justification: Polynomial.cyclotomic is exactly the cyclotomic polynomial

verdict: wrong
note: Wrong label. Judson defines Phi_p for p prime only; Polynomial.cyclotomic n is defined for every n: more_general.


## 3. `euclidean-domain` — proposed: **exact** (confidence 0.95)

Judson (Euclidean domain):

> Let $D$ be an integral domain such that there is a function $\nu: D \setminus \{0\} \to \mathbb N_0 = \mathbb N \cup \{0\}$ satisfying the following conditions. $\nu(a)$ Euclidean valuation of $a$ If $a$ and $b$ are nonzero elements in $D$, then $\nu(a) \leq \nu(ab)$. Let $a, b \in D$ and suppose that $b \neq 0$. Then there exist elements $q, r \in D$ such that $a = bq + r$ and either $r = 0$ or $

mathlib `EuclideanDomain` (defines):

> Type u → Type u

lean_verified: not_applicable

Justification: EuclideanDomain is exactly Judson's Euclidean domain

verdict: wrong
note: Wrong label. Mathlib's EuclideanDomain uses an arbitrary well-founded relation and drops nu(a) <= nu(ab): a different, more general axiomatisation. Item 38 labels the same structure reformulated, so the two are inconsistent.


## 4. `euclidean-is-ufd` — proposed: **exact** (confidence 0.85)

Judson (every Euclidean domain is a UFD):

> Every Euclidean domain is a unique factorization domain.

mathlib `PrincipalIdealRing.to_uniqueFactorizationMonoid` (characterizes):

> ∀ {R : Type u} [inst : CommRing R] [IsDomain R] [IsPrincipalIdealRing R], UniqueFactorizationMonoid R

lean_verified: not_formalised

Justification: transitively: Euclidean domains are PIDs and PIDs are UFMs in mathlib instances

verdict: ok
note: Only the PID->UFD link is listed. The ED->PID instance isn't in the extracted data, so that's a scope gap, not an alignment error.


## 5. `evaluation-homomorphism` — proposed: **exact** (confidence 0.9)

Judson (evaluation homomorphism):

> The map $\phi_{\alpha}: R[x] \rightarrow R$ is called the evaluation homomorphismHomomorphismevaluation at $\alpha$.

mathlib `Polynomial.evalRingHom` (defines):

> ?

lean_verified: not_applicable

Justification: Polynomial.evalRingHom is exactly the evaluation homomorphism at a ring element

verdict: ok


## 6. `field-of-fractions` — proposed: **exact** (confidence 0.85)

Judson (field of fractions):

> The field $F_D$ in the referenced result is called the field of fractionsFieldof fractions or field of quotientsFieldof quotients of the integral domain $D$.

mathlib `FractionRing` (defines):

> ?

mathlib `IsFractionRing` (characterizes):

> ?

lean_verified: not_applicable

Justification: FractionRing is the field of fractions construction and IsFractionRing the characterizing predicate

verdict: ok


## 7. `field-of-fractions-is-field` — proposed: **exact** (confidence 0.8)

Judson (field of fractions is a field):

> The set of equivalence classes of $S$, $F_D$, under the equivalence relation $\sim$, together with the operations of addition and multiplication defined by $[a, b] + [c, d] & = [ad + b c, b d]$ $[ a, b] \cdot [c, d] & = [ac, b d]$, is a field.

mathlib `FractionRing` (characterizes):

> ?

lean_verified: not_formalised

Justification: FractionRing carries the field instance by construction in mathlib

verdict: wrong
note: Result concept realized by the bare FractionRing definition. FractionRing.field (in the data as a boundary node) is the instance that states the result.


## 8. `finite-domain-is-field` — proposed: **exact** (confidence 0.95)

Judson (every finite integral domain is a field):

> Every finite integral domain is a field.

mathlib `Finite.isField_of_domain` (characterizes):

> ?

lean_verified: verified_full

```lean
set_option maxHeartbeats 800000 in
theorem check_finite_domain_is_field  (D : Type*) [CommRing D] [IsDomain D] [Finite D] :
    IsField D := by
  exact?
```

Justification: Finite.isField_of_domain is exactly Judson's theorem that every finite integral domain is a field

verdict: ok
note: Lean check is faithful.


## 9. `gauss-lemma-primitive` — proposed: **exact** (confidence 0.85)

Judson (Gauss's lemma for primitive polynomials):

> Let $D$ be a UFD and let $f(x)$ and $g(x)$ be primitive polynomials in $D[x]$. Then $f(x) g(x)$ is primitive.

mathlib `Polynomial.IsPrimitive.mul` (characterizes):

> ∀ {R : Type u_1} [inst : CommRing R] [NormalizedGCDMonoid R] {p q : Polynomial R}, p.IsPrimitive → q.IsPrimitive → (p * q).IsPrimitive

lean_verified: verified_full

```lean
set_option maxHeartbeats 800000 in
theorem check_gauss_lemma_primitive  (R : Type*) [CommRing R] [NormalizedGCDMonoid R] {p q : Polynomial R}
    (hp : p.IsPrimitive) (hq : q.IsPrimitive) :
    (p * q).IsPrimitive := by
  exact?
```

Justification: Polynomial.IsPrimitive.mul is exactly Gauss's lemma: the product of primitive polynomials is primitive

verdict: ok


## 10. `indeterminate` — proposed: **exact** (confidence 0.85)

Judson (indeterminate):

> Throughout this chapter we shall assume that $R$ is a commutative ring with identity. Any expression of the form f(x) = \sum^{n}_{i=0} a_i x^i = a_0 + a_1 x +a_2 x^2 + \cdots + a_n x^n, where $a_i \in R$ and $a_n \neq 0$, is called a polynomial over $R$Polynomialdefinition of with indeterminateIndeterminate $x$. The elements $a_0, a_1, \ldots, a_n$ are called the coefficients of $f$. The coefficie

mathlib `Polynomial.X` (defines):

> {R : Type u} → [inst : Semiring R] → Polynomial R

lean_verified: not_applicable

Justification: Polynomial.X is exactly the indeterminate x

verdict: ok


## 11. `indeterminates-with-coefficients-in` — proposed: **exact** (confidence 0.7)

Judson (indeterminates with coefficients in):

> We also want to consider polynomials in two or more variables, such as $x^2 - 3 x y + 2 y^3$. Let $R$ be a ring and suppose that we are given two indeterminates $x$ and $y$. Certainly we can form the ring $(R[x])[y]$. It is straightforward but perhaps tedious to show that $(R[x])[y] \cong R([y])[x]$. We shall identify these two rings by this isomorphism and simply write $R[x,y]$. The ring $R[x, y]

mathlib `Polynomial` (defines):

> (R : Type u_1) → [Semiring R] → Type u_1

lean_verified: not_applicable

Justification: multivariate polynomials are MvPolynomial in mathlib, outside scope; single-variable case is Polynomial

verdict: wrong
note: False scope claim: MvPolynomial is in the data (boundary node), and item 17 uses MvPolynomial.uniqueFactorizationMonoid. Boundary realizations are used elsewhere (FractionRing, ZMod), so this should be MvPolynomial.


## 12. `integral-domain` — proposed: **exact** (confidence 0.9)

Judson (integral domain):

> If there is an element $1 \in R$ such that $1 \neq 0$ and $1a = a1 = a$ for each element $a \in R$, we say that $R$ is a ring with unityRingwith unity or Ringwith identityidentity. A ring $R$ for which $ab = ba$ for all $a, b$ in $R$ is called a RingcommutativeCommutative ringscommutative ring. A commutative ring $R$ with identity is called an integral domainIntegral domain if, for every $a, b \in

mathlib `IsDomain` (defines):

> (α : Type u) → [Semiring α] → Prop

lean_verified: not_applicable

Justification: IsDomain is a commutative ring with no zero divisors, mathlib's integral domain

verdict: ok


## 13. `irreducible-transfer-lemma` — proposed: **exact** (confidence 0.85)

Judson (irreducibility transfers between D[x] and F[x]):

> Let $D$ be a UFD and $F$ its field of fractions. A primitive polynomial $p(x)$ in $D[x]$ is irreducible in $F[x]$ if and only if it is irreducible in $D[x]$.

mathlib `Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map` (characterizes):

> ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : Field K] [inst_2 : Algebra R K] [IsFractionRing R K] [IsDomain R] [IsGCDMonoid R] {p : Polynomial R}, p.IsPrimitive → (Irreducible p ↔ Irreducible (Polynomial.map (algebraMap R K) p))

lean_verified: verified_full

```lean
set_option maxHeartbeats 800000 in
theorem check_irreducible_transfer_lemma  (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {p : Polynomial R} (hp : p.IsPrimitive) :
    Irreducible p ↔ Irreducible (p.map (algebraMap R (FractionRing R))) := by
  exact?
```

Justification: Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map is exactly the transfer: primitive irreducible over F iff irreducible over D

verdict: ok
note: Lean check is faithful.


## 14. `maximal-ideal` — proposed: **exact** (confidence 0.95)

Judson (maximal ideal):

> A proper ideal $M$ of a ring $R$ is a maximal idealIdealmaximalMaximal ideal of $R$ if the ideal $M$ is not a proper subset of any ideal of $R$ except $R$ itself. That is, $M$ is a maximal ideal if for any ideal $I$ properly containing $M$, $I = R$. The following theorem completely characterizes maximal ideals for commutative rings with identity in terms of their corresponding factor rings.

mathlib `Ideal.IsMaximal` (defines):

> {α : Type u} → [inst : Semiring α] → Ideal α → Prop

lean_verified: not_applicable

Justification: Ideal.IsMaximal is exactly Judson's maximal ideal

verdict: ok


## 15. `monic-factorization-descent` — proposed: **exact** (confidence 0.75)

Judson (monic factorization descends):

> Let $D$ be a UFD and $F$ its field of fractions. If $p(x)$ is a monic polynomial in $D[x]$ with $p(x) = f(x) g(x)$ in $F[x]$, then $p(x) = f_1(x) g_1(x)$, where $f_1(x)$ and $g_1(x)$ are in $D[x]$. Furthermore, $\deg f(x) = \deg f_1(x)$ and $\deg g(x) = \deg g_1(x)$.

mathlib `Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map` (characterizes):

> ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : Field K] [inst_2 : Algebra R K] [IsFractionRing R K] [IsIntegrallyClosed R] {p : Polynomial R}, p.Monic → (Irreducible p ↔ Irreducible (Polynomial.map (algebraMap R K) p))

lean_verified: not_formalised

Justification: monic factorization descent is the content of the monic irreducibility transfer theorem

verdict: wrong
note: Different statement. Judson's lemma is about a monic factorization in F[x] descending to D[x] with the same degrees; the mathlib lemma is an irreducibility equivalence, which follows from it but isn't it.


## 16. `monic-polynomial` — proposed: **exact** (confidence 0.9)

Judson (monic polynomial):

> Throughout this chapter we shall assume that $R$ is a commutative ring with identity. Any expression of the form f(x) = \sum^{n}_{i=0} a_i x^i = a_0 + a_1 x +a_2 x^2 + \cdots + a_n x^n, where $a_i \in R$ and $a_n \neq 0$, is called a polynomial over $R$Polynomialdefinition of with indeterminateIndeterminate $x$. The elements $a_0, a_1, \ldots, a_n$ are called the coefficients of $f$. The coefficie

mathlib `Polynomial.Monic` (defines):

> {R : Type u} → [inst : Semiring R] → Polynomial R → Prop

lean_verified: not_applicable

Justification: Polynomial.Monic is exactly Judson's monic polynomial

verdict: ok


## 17. `multivariate-polynomial-is-ufd` — proposed: **exact** (confidence 0.85)

Judson (multivariate polynomial rings over a UFD are UFDs):

> Let $D$ be a UFD. Then $D[x_1, \ldots, x_n]$ is a UFD.

mathlib `MvPolynomial.uniqueFactorizationMonoid` (characterizes):

> ∀ (σ : Type v) {D : Type u} [inst : CommRing D] [UniqueFactorizationMonoid D], UniqueFactorizationMonoid (MvPolynomial σ D)

lean_verified: verified_full

```lean
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.CardPowDegree
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Monomial
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Po
```

Justification: MvPolynomial.uniqueFactorizationMonoid is exactly the instance that multivariate polynomials over a UFD form a UFD

verdict: ok


## 18. `pid-maximal-iff-irreducible` — proposed: **exact** (confidence 0.85)

Judson (PID maximal ideal iff irreducible):

> Let $D$ be a PID and $\langle p \rangle$ be a nonzero ideal in $D$. Then $\langle p \rangle$ is a maximal ideal if and only if $p$ is irreducible.

mathlib `PrincipalIdealRing.isMaximal_of_irreducible` (characterizes):

> ∀ {R : Type u} [inst : CommSemiring R] [IsPrincipalIdealRing R] {p : R}, Irreducible p → Ideal.IsMaximal (R ∙ p)

mathlib `Ideal.irreducible_iff_isMaximal_span_singleton` (characterizes):

> ∀ {R : Type u} [inst : CommSemiring R] [IsPrincipalIdealRing R] [IsDomain R] {p : R}, p ≠ 0 → (Irreducible p ↔ Ideal.IsMaximal (R ∙ p))

lean_verified: verified_partial

```lean
set_option maxHeartbeats 800000 in
theorem check_pid_maximal_iff_irreducible  (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {p : R} (hp : Irreducible p) :
    (Ideal.span {p}).IsMaximal := by
  exact?
```

Justification: the PID version is exactly mathlib's irreducible-iff-maximal-span equivalence

verdict: ok
note: verified_partial is honest: the check covers one direction.


## 19. `polynomial-degree-additive` — proposed: **exact** (confidence 0.9)

Judson (degree of a product and R[x] a domain):

> Let $p(x)$ and $q(x)$ be polynomials in $R[x]$, where $R$ is an integral domain. Then $\deg p(x) + \deg q(x) = \deg( p(x) q(x) )$. Furthermore, $R[x]$ is an integral domain.

mathlib `Polynomial.degree_mul` (characterizes):

> ∀ {R : Type u} [inst : Semiring R] [NoZeroDivisors R] {p q : Polynomial R}, (p * q).degree = p.degree + q.degree

lean_verified: verified_partial

```lean
set_option maxHeartbeats 800000 in
theorem check_polynomial_degree_additive  (R : Type*) [CommRing R] [IsDomain R] (p q : Polynomial R) :
    (p * q).degree = p.degree + q.degree := by
  exact?
```

Justification: Polynomial.degree_mul states degree of product is the sum of degrees for NoZeroDivisors base rings, which includes domains

verdict: wrong
note: Bundled statement with half covered: the 'R[x] is an integral domain' part has no realization, so the label should be partial (as the verified_partial status already implies).


## 20. `polynomial-division-algorithm` — proposed: **exact** (confidence 0.8)

Judson (division algorithm for polynomials):

> Let $f(x)$ and $g(x)$ be polynomials in $F[x]$, where $F$ is a field and $g(x)$ is a nonzero polynomial. Then there exist unique polynomials $q(x), r(x) \in F[x]$ such that f(x) = g(x) q(x) + r(x), where either $\deg r(x) \lt \deg g(x)$ or $r(x)$ is the zero polynomial.

mathlib `Polynomial.instEuclideanDomain` (characterizes):

> {R : Type u} → [inst : Field R] → EuclideanDomain (Polynomial R)

lean_verified: not_formalised

```lean
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.CardPowDegree
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Monomial
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Po
```

Justification: the EuclideanDomain instance on K[x] is exactly division with remainder for field coefficients; the monic-divisor version is divByMonic

verdict: wrong
note: Uniqueness is half the theorem and isn't covered: Polynomial.div_modByMonic_unique and Polynomial.degree_mod_lt are in the data. The EuclideanDomain instance alone gives existence only. Should be partial or list those.


## 21. `quotient-ring` — proposed: **exact** (confidence 0.85)

Judson (quotient ring):

> The ring $R/I$ in the referenced result is called the factorRingfactor or Ringquotientquotient ring. Just as with group homomorphisms and normal subgroups, there is a relationship between ring homomorphisms and ideals.

mathlib `Ideal.Quotient.mk` (characterizes):

> {R : Type u} → [inst : Ring R] → (I : Ideal R) → [inst_1 : I.IsTwoSided] → R →+* R ⧸ I

lean_verified: not_applicable

Justification: the quotient ring construction is Ideal.Quotient with canonical projection Ideal.Quotient.mk

verdict: wrong
note: Realized by the projection map Ideal.Quotient.mk, not the quotient ring. Ideal.Quotient.ring / Ideal.Quotient.commRing (in the data) are the ring structure.


## 22. `quotient-ring-exists` — proposed: **exact** (confidence 0.85)

Judson (quotient of a ring by an ideal is a ring):

> Let $I$ be an ideal of $R$. The factor group $R/I$ is a ring with multiplication defined by (r + I)(s + I) = rs + I.

mathlib `Ideal.Quotient.instRingQuotient` (characterizes):

> {R : Type u_1} → [inst : CommRing R] → (I : Ideal R) → Ring (R ⧸ I)

lean_verified: not_formalised

Justification: the quotient ring construction is Ideal.Quotient and instRingQuotient is the ring instance on it; the theorem is the construction itself

verdict: ok


## 23. `ring-arithmetic-identities` — proposed: **exact** (confidence 0.9)

Judson (ring arithmetic identities):

> Let $R$ be a ring with $a, b \in R$. Then $a0 = 0a = 0$; $a(-b) = (-a)b = -ab$; $(-a)(-b) =ab$.

mathlib `MonoidWithZero.mul_zero` (characterizes):

> ?

mathlib `MulZeroClass.zero_mul` (characterizes):

> ?

lean_verified: not_formalised

Justification: the identities a0 = 0a = 0 are MulZeroClass/MonoidWithZero lemmas in mathlib's typeclass hierarchy; negation identities are ring lemmas at the same generality

verdict: wrong
note: Only a0 = 0a = 0 is realized. a(-b) = -ab and (-a)(-b) = ab are mul_neg, neg_mul and neg_mul_neg, all in the data. Should list them or be partial.


## 24. `ring-characteristic` — proposed: **exact** (confidence 0.9)

Judson (characteristic of a ring):

> For any nonnegative integer $n$ and any element $r$ in a ring $R$ we write $r + \cdots + r$ ($n$ times) as $nr$. We define the characteristicCharacteristic of a ringRingcharacteristic of of a ring $R$ to be the least positive integer $n$ such that $nr = 0$ for all $r \in R$. If no such integer exists, then the characteristic of $R$ is defined to be $0$. We will denote the characteristic of $R$ by 

mathlib `ringChar` (defines):

> ?

mathlib `CharP` (characterizes):

> ?

lean_verified: not_applicable

Justification: ringChar is the characteristic of a ring and CharP the characteristic-p typeclass

verdict: ok


## 25. `ring-finitely-generated` — proposed: **exact** (confidence 0.8)

Judson (finitely generated ideal):

> An ideal of a commutative ring $R$ is said to be finitely generated if there exist elements $a_1, \ldots, a_n$ in $R$ such that every element $r$ in the ideal can be written as $a_1 r_1 + \cdots + a_n r_n$ for some $r_1, \ldots, r_n$ in $R$. Prove that $R$ satisfies the ascending chain condition if and only if every ideal of $R$ is finitely generated.

mathlib `Ideal.FG` (defines):

> ?

lean_verified: not_applicable

Justification: Ideal.FG is the finitely-generated predicate for ideals

verdict: ok


## 26. `ring-homomorphism-properties` — proposed: **exact** (confidence 0.8)

Judson (ring homomorphism properties):

> Let $\phi: R \rightarrow S$ be a ring homomorphism. If $R$ is a commutative ring, then $\phi(R)$ is a commutative ring. $\phi( 0 ) = 0$. Let $1_R$ and $1_S$ be the identities for $R$ and $S$, respectively. If $\phi$ is onto, then $\phi(1_R) = 1_S$. If $R$ is a field and $\phi(R) \neq \{ 0 \}$, then $\phi(R)$ is a field.

mathlib `RingHom.map_zero` (characterizes):

> ∀ {α : Type u_2} {β : Type u_3} {x : NonAssocSemiring α} {x_1 : NonAssocSemiring β} (f : α →+* β), f 0 = 0

mathlib `RingHom.map_neg` (characterizes):

> ∀ {α : Type u_2} {β : Type u_3} [inst : NonAssocRing α] [inst_1 : NonAssocRing β] (f : α →+* β) (x : α), f (-x) = -f x

mathlib `RingHom.map_sub` (characterizes):

> ∀ {α : Type u_2} {β : Type u_3} [inst : NonAssocRing α] [inst_1 : NonAssocRing β] (f : α →+* β) (x y : α), f (x - y) = f x - f y

mathlib `RingHom.map_one` (characterizes):

> ∀ {α : Type u_2} {β : Type u_3} {x : NonAssocSemiring α} {x_1 : NonAssocSemiring β} (f : α →+* β), f 1 = 1

mathlib `RingHom.map_mul` (characterizes):

> ∀ {α : Type u_2} {β : Type u_3} {x : NonAssocSemiring α} {x_1 : NonAssocSemiring β} (f : α →+* β) (a b : α), f (a * b) = f a * f b

mathlib `RingHom.map_add` (characterizes):

> ∀ {α : Type u_2} {β : Type u_3} {x : NonAssocSemiring α} {x_1 : NonAssocSemiring β} (f : α →+* β) (a b : α), f (a + b) = f a + f b

lean_verified: not_formalised

Justification: Judson's proposition lists the homomorphism properties separately; mathlib states each as its own lemma in the RingHom API

verdict: wrong
note: Mostly not covered: 'image of a commutative ring is commutative' and 'image of a field is a field' have no realizations, and the listed map_add/map_mul are just the homomorphism axioms. Also, mathlib ring homs always preserve 1 while Judson only gets phi(1)=1 for onto maps (the unity convention again). Should be partial at best.


## 27. `subring` — proposed: **exact** (confidence 0.95)

Judson (subring):

> Just as we have subgroups of groups, we have an analogous class of substructures for rings. A subringSubring $S$ of a ring $R$ is a subset $S$ of $R$ such that $S$ is also a ring under the inherited operations from $R$.

mathlib `Subring` (defines):

> (R : Type u) → [NonAssocRing R] → Type u

lean_verified: not_applicable

Justification: Subring is exactly Judson's subring

verdict: wrong
note: Judson's rings don't require a unity (see item 40, where the agent says so itself). Mathlib's Subring must contain 1; Judson's needn't. NonUnitalSubring (in the data) is the exact match.


## 28. `ufd-polynomial-is-ufd` — proposed: **exact** (confidence 0.9)

Judson (D[x] is a UFD when D is):

> If $D$ is a UFD, then $D[x]$ is a UFD.

mathlib `Polynomial.uniqueFactorizationMonoid` (characterizes):

> ∀ {D : Type u} [inst : CommRing D] [UniqueFactorizationMonoid D], UniqueFactorizationMonoid (Polynomial D)

lean_verified: verified_full

```lean
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.CardPowDegree
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Monomial
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Po
```

Justification: Polynomial.uniqueFactorizationMonoid is exactly the instance that D[x] is a UFD when D is

verdict: ok


## 29. `chinese-remainder-lemma` — proposed: **more_general** (confidence 0.75)

Judson (chinese remainder lemma for two moduli):

> Let $m$ and $n$ be positive integers such that $\gcd( m, n) = 1$. Then for $a, b \in {\mathbb Z}$ the system $x & \equiv a \pmod{m}$ $x & \equiv b \pmod{n}$ has a solution. If $x_1$ and $x_2$ are two solutions of the system, then $x_1 \equiv x_2 \pmod{mn}$.

mathlib `Ideal.quotientInfEquivQuotientProd` (characterizes):

> {R : Type u_2} → [inst : CommRing R] → (I J : Ideal R) → IsCoprime I J → R ⧸ I ⊓ J ≃+* (R ⧸ I) × R ⧸ J

lean_verified: not_formalised

Justification: the two-modulus case is the coprime-ideals product isomorphism instantiated on integers; mathlib's version is for pairwise coprime ideals in any commutative ring

verdict: ok


## 30. `chinese-remainder-theorem` — proposed: **more_general** (confidence 0.85)

Judson (chinese remainder theorem):

> Let $n_1, n_2, \ldots, n_k$ be positive integers such that $\gcd(n_i, n_j) = 1$ for $i \neq j$. Then for any integers $a_1, \ldots, a_k$, the system $x & \equiv a_1 \pmod{n_1}$ $x & \equiv a_2 \pmod{n_2}$ $& \aatavdots{\equiv}$ $x & \equiv a_k \pmod{n_k}$ has a solution. Furthermore, any two solutions of the system are congruent modulo $n_1 n_2 \cdots n_k$.

mathlib `Ideal.quotientInfRingEquivPiQuotient` (characterizes):

> {R : Type u_2} → [inst : CommRing R] → {ι : Type u_3} → [Finite ι] → (f : ι → Ideal R) → Pairwise (Function.onFun IsCoprime f) → R ⧸ ⨅ i, f i ≃+* ((i : ι) → R ⧸ f i)

lean_verified: verified_partial

```lean
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.CardPowDegree
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Monomial
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Po
```

Justification: Ideal.quotientInfRingEquivPiQuotient is the ideal-theoretic CRT for pairwise coprime ideals; Judson's integer congruence system is the Z instantiation

verdict: ok


## 31. `derivative` — proposed: **none** (confidence 0.65)

Judson (derivative):

> Let $F$ be a field and $f(x) = a_0 + a_1 x + \cdots + a_n x^n$ be in $F[x]$. Define $f'(x) = a_1 + 2 a_2 x + \cdots + n a_n x^{n - 1}$ to be the derivative of $f(x)$. Prove that (f + g)'(x) = f'(x) + g'(x). Conclude that we can define a homomorphism of abelian groups $D: F[x] \rightarrow F[x]$ by $D(f(x)) = f'(x)$. Calculate the kernel of $D$ if $\chr F = 0$. Calculate the kernel of $D$ if $\chr F

mathlib: *(no realization — labelled none)*

lean_verified: not_applicable

Justification: the formal derivative of polynomials is in Algebra.Polynomial.Derivative, outside the scoped basic polynomial modules

verdict: wrong
note: Polynomial.derivative is in the data as a boundary node; boundary realizations are used elsewhere, so 'none, out of scope' is inconsistent.


## 32. `domain-characteristic-prime` — proposed: **none** (confidence 0.55)

Judson (domain characteristic is prime or zero):

> The characteristic of an integral domain is either prime or zero.

mathlib: *(no realization — labelled none)*

lean_verified: not_formalised

Justification: no standalone theorem in the scoped modules states that a domain's characteristic is prime or zero; the fact is spread across CharP machinery

verdict: ok
note: The direct lemma isn't in the extracted data, so none is defensible.


## 33. `polynomial-gcd-linear-combination` — proposed: **none** (confidence 0.55)

Judson (polynomial gcd is a linear combination):

> Let $F$ be a field and suppose that $d(x)$ is a greatest common divisor of two polynomials $p(x)$ and $q(x)$ in $F[x]$. Then there exist polynomials $r(x)$ and $s(x)$ such that d(x) = r(x) p(x) + s(x) q(x). Furthermore, the greatest common divisor of two polynomials is unique.

mathlib: *(no realization — labelled none)*

lean_verified: not_formalised

Justification: the bezout-style linear combination for polynomial gcds was not found in the scoped modules; IsBezout machinery exists but the polynomial statement appears absent in scope

verdict: wrong
note: False absence claim: EuclideanDomain.gcd_eq_gcd_ab (Mathlib/Algebra/EuclideanDomain/Basic.lean, in scope) is Bezout for Euclidean domains, which includes F[x].


## 34. `rings-example-field` — proposed: **none** (confidence 0.6)

Judson (Rings: example 2):

> Under the ordinary operations of addition and multiplication, all of the familiar number systems are rings: the rationals, ${\mathbb Q}$; the real numbers, ${\mathbb R}$; and the complex numbers, ${\mathbb C}$. Each of these rings is a field.

mathlib: *(no realization — labelled none)*

lean_verified: not_applicable

Justification: worked example instantiating definitions; mathlib has no worked-example registry to align it to

verdict: ok


## 35. `rings-example-gaussian-integers` — proposed: **none** (confidence 0.6)

Judson (Rings: example 9):

> If $i^2 = -1$, then the set ${\mathbb Z}[ i ] = \{ m + ni: m, n \in {\mathbb Z} \}$ forms a ring known as the Gaussian integersGaussian integers. $\mathbb Z[i]$ the Gaussian integers It is easily seen that the Gaussian integers are a subring of the complex numbers since they are closed under addition and multiplication. Let $\alpha = a + bi$ be a unit in ${\mathbb Z}[ i ]$. Then $\overline{\alpha}

mathlib: *(no realization — labelled none)*

lean_verified: not_applicable

Justification: worked example instantiating definitions; mathlib has no worked-example registry to align it to

verdict: ok


## 36. `trivial-ideals` — proposed: **none** (confidence 0.65)

Judson (trivial ideals):

> Every ring $R$ has at least two ideals, $\{ 0 \}$ and $R$. These ideals are called the Idealtrivialtrivial ideals.

mathlib: *(no realization — labelled none)*

lean_verified: not_applicable

Justification: no named mathlib definition bundles the pair of trivial ideals as a concept

verdict: wrong
note: Inconsistent with group theory, where trivial-subgroup is realized as Subgroup.instBot. Here the zero ideal is bottom (Ideal.zero_eq_bot is in the data) and R is top.


## 37. `acc` — proposed: **reformulated** (confidence 0.8)

Judson (ascending chain condition):

> Any commutative ring satisfying the condition in the referenced result is said to satisfy the ascending chain condition,Ascending chain condition or ACC. Such rings are called Noetherian rings,RingNoetherian after Emmy Noether.

mathlib `IsNoetherian` (characterizes):

> ?

lean_verified: not_applicable

Justification: the ascending chain condition is reformulated in mathlib as the noetherian property IsNoetherian (well-foundedness of the submodule order)

verdict: ok
note: IsNoetherianRing would be slightly more precise.


## 38. `euclidean-valuation` — proposed: **reformulated** (confidence 0.85)

Judson (Euclidean valuation):

> Let $D$ be an integral domain such that there is a function $\nu: D \setminus \{0\} \to \mathbb N_0 = \mathbb N \cup \{0\}$ satisfying the following conditions. $\nu(a)$ Euclidean valuation of $a$ If $a$ and $b$ are nonzero elements in $D$, then $\nu(a) \leq \nu(ab)$. Let $a, b \in D$ and suppose that $b \neq 0$. Then there exist elements $q, r \in D$ such that $a = bq + r$ and either $r = 0$ or $

mathlib `EuclideanDomain` (characterizes):

> Type u → Type u

lean_verified: not_applicable

Justification: the Euclidean valuation is bundled inside the EuclideanDomain structure as its remainder-estimate field rather than a standalone definition

verdict: ok


## 39. `polynomial-ring-is-ring` — proposed: **reformulated** (confidence 0.8)

Judson (R[x] is a commutative ring with identity):

> Let $R$ be a commutative ring with identity. Then $R[x]$ is a commutative ring with identity.

mathlib `Polynomial` (characterizes):

> (R : Type u_1) → [Semiring R] → Type u_1

lean_verified: not_formalised

Justification: definitional in mathlib: the polynomial type carries its ring structure by construction

verdict: ok
note: The CommRing instance on Polynomial isn't in the extracted data, so 'definitional' is defensible here.


## 40. `ring-unity` — proposed: **reformulated** (confidence 0.85)

Judson (ring with unity):

> If there is an element $1 \in R$ such that $1 \neq 0$ and $1a = a1 = a$ for each element $a \in R$, we say that $R$ is a ring with unityRingwith unity or Ringwith identityidentity. A ring $R$ for which $ab = ba$ for all $a, b$ in $R$ is called a RingcommutativeCommutative ringscommutative ring. A commutative ring $R$ with identity is called an integral domainIntegral domain if, for every $a, b \in

mathlib `Ring` (defines):

> Type u → Type u

lean_verified: not_applicable

Justification: mathlib Ring bundles a multiplicative identity already; a ring without unity is the weaker NonUnitalRing, so Judson's 'ring with unity' is mathlib's default Ring rather than a separate definition

verdict: ok
note: Correct, and it shows the agent knew Judson's rings are non-unital, which contradicts items 1 and 27 and the core ring/RingHom alignments.

