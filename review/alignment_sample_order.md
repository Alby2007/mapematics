# Alignment review sample — order theory (Brief 9)

Reviewed by Claude Opus 5.5 (a different model from the one that made the alignments; not a human review). Claims checked against data/mathlib_order/nodes.jsonl and the pinned mathlib source.

alignment-sha256: 3ac4fc2dfada809311b8d52e6614ec526406af5d096948a32828670c14e393e6
seed: 20261216

40 alignments drawn by seeded random from the order alignment,
stratified across labels.
Fill in the `verdict:` line with `ok`, `wrong`, or `unsure`.

## 1. `term-boolean-poset` — proposed: **exact** (confidence 0.9)

Textbook:

> We begin the study of lattices and Boolean algebras by generalizing the idea of inequality. Recall that a relation on a set $X$ is a subset of $X \times X$. A relation $P$ on $X$ is called a partial orderPartial order of $X$ if it satisfies the following axioms. The relation is reflexive: $(a, a) \in P$ for all $a \in X$. The relation is antisymmetric: if $(a,b) \in P$ and $(b,a) \in P$, then $a = b$. The relation is transitive: if $(a, b) \in P$ and $(b, c) \in P$, then $(a, c) \in P$. We will usually write $a \preceq b$ to mean $(a, b) \in P$ unless some symbol is naturally associated with a

mathlib `PartialOrder` (defines):

> (statement text unavailable in extraction data)

lean_verified: not_applicable

Justification: Synonym — same realization.

verdict: ok
note: 

## 2. `term-boolean-least-upper-bound` — proposed: **exact** (confidence 0.95)

Textbook:

> Let $Y$ be a subset of a poset $X$. An element $u$ in $X$ is an upper boundUpper bound of $Y$ if $a \preceq u$ for every element $a \in Y$. If $u$ is an upper bound of $Y$ such that $u \preceq v$ for every other upper bound $v$ of $Y$, then $u$ is called a least upper boundLeast upper bound or supremumSupremum of $Y$. An element $l$ in $X$ is said to be a lower boundLower bound of $Y$ if $l \preceq a$ for all $a \in Y$. If $l$ is a lower bound of $Y$ such that $k \preceq l$ for every other lower bound $k$ of $Y$, then $l$ is called a greatest lower boundGreatest lower bound or infimumInfimum o

mathlib `IsLUB` (defines):

> {α : Type u_1} → [LE α] → Set α → α → Prop

lean_verified: not_applicable

Justification: Judson: an upper bound below every upper bound. IsLUB s a is exactly this.

verdict: ok
note: 

## 3. `judson-boolean-lemma-4` — proposed: **exact** (confidence 0.9)

Textbook:

> Let $B$ be a Boolean algebra and $b$ and $c$ be elements in $B$ such that $b \not\preceq c$. Then there exists an atom $a \in B$ such that $a \preceq b$ and $a \not\preceq c$.

mathlib `BooleanAlgebra.le_iff_atom_le_imp` (defines):

> ∀ {α : Type u_4} [inst : BooleanAlgebra α] [IsAtomic α] {x y : α}, x ≤ y ↔ ∀ (a : α), IsAtom a → a ≤ x → a ≤ y

lean_verified: not_applicable

Justification: Judson L4: x <= y iff every atom below x is below y. mathlib BooleanAlgebra.le_iff_atom_le_imp is exactly this.

verdict: unsure
note: Judson's lemma needs finiteness (it fails in an atomless Boolean algebra); mathlib's le_iff_atom_le_imp assumes IsAtomic. Content right, but the label should be more_general rather than exact.

## 4. `term-boolean-partial-order` — proposed: **exact** (confidence 0.95)

Textbook:

> We begin the study of lattices and Boolean algebras by generalizing the idea of inequality. Recall that a relation on a set $X$ is a subset of $X \times X$. A relation $P$ on $X$ is called a partial orderPartial order of $X$ if it satisfies the following axioms. The relation is reflexive: $(a, a) \in P$ for all $a \in X$. The relation is antisymmetric: if $(a,b) \in P$ and $(b,a) \in P$, then $a = b$. The relation is transitive: if $(a, b) \in P$ and $(b, c) \in P$, then $(a, c) \in P$. We will usually write $a \preceq b$ to mean $(a, b) \in P$ unless some symbol is naturally associated with a

mathlib `PartialOrder` (defines):

> (statement text unavailable in extraction data)

lean_verified: not_applicable

Justification: Judson: reflexive, antisymmetric, transitive relation. mathlib PartialOrder bundles exactly these (extends Preorder with antisymmetry).

verdict: ok
note: 

## 5. `judson-boolean-theorem-2` — proposed: **exact** (confidence 0.9)

Textbook:

> If $L$ is a lattice, then the binary operations $\vee$ and $\wedge$ satisfy the following properties for $a, b, c \in L$. Commutative laws: $a \vee b = b \vee a$ and $a \wedge b = b \wedge a$. Associative laws: $a \vee ( b \vee c) = (a \vee b) \vee c$ and $a \wedge (b \wedge c) = (a \wedge b) \wedge c$. Idempotent laws: $a \vee a = a$ and $a \wedge a = a$. Absorption laws: $a \vee (a \wedge b) = a$ and $a \wedge ( a \vee b ) =a$.

mathlib `sup_comm` (related):

> (statement text unavailable in extraction data)

mathlib `sup_assoc` (related):

> (statement text unavailable in extraction data)

lean_verified: not_applicable

Justification: Judson T2: lattice laws — commutativity, associativity, idempotence, absorption. All are theorems of mathlib lattices: sup_comm/inf_comm, sup_assoc/inf_assoc, sup_idem/inf_idem, inf_sup_self/sup_inf_self.

verdict: ok
note: Multi-part lattice laws; related-role realizations cover every part.

## 6. `term-boolean-smallest-element` — proposed: **exact** (confidence 0.85)

Textbook:

> Let us investigate the example of the power set, ${\mathcal P}(X)$, of a set $X$ more closely. The power set is a lattice that is ordered by inclusion. By the definition of the power set, the largest element in ${\mathcal P}(X)$ is $X$ itself and the smallest element is $\emptyset$, the empty set. For any set $A$ in ${\mathcal P}(X)$, we know that $A \cap X = A$ and $A \cup \emptyset = A$. This suggests the following definition for lattices. An element $I$ in a poset $X$ is a largest elementPosetlargest element in if $a \preceq I$ for all $a \in X$. $I$ largest element in a lattice An element 

mathlib `IsLeast` (defines):

> {α : Type u_1} → [LE α] → Set α → α → Prop

mathlib `OrderBot` (related):

> (statement text unavailable in extraction data)

lean_verified: not_applicable

Justification: Dual.

verdict: ok
note: 

## 7. `term-boolean-reflexive` — proposed: **reformulated** (confidence 0.6)

Textbook:

> The relation is reflexive: $(a, a) \in P$ for all $a \in X$.

mathlib `IsRefl` (boundary):

> (statement text unavailable in extraction data)

lean_verified: not_applicable

Justification: Reflexivity in mathlib lives as refl lemmas per relation and in typeclasses outside the extracted scope; no standalone scoped node. [boundary realization added: Reflexivity exists as the IsRefl typeclass family — outside the extracted scope (boundary realization).]

verdict: ok
note: 

## 8. `term-boolean-atom` — proposed: **exact** (confidence 0.9)

Textbook:

> We will show that any finite Boolean algebra is isomorphic to the Boolean algebra obtained by taking the power set of some finite set $X$. We will need a few lemmas and definitions before we prove this result. Let $B$ be a finite Boolean algebra. An element $a \in B$ is an atomAtomBoolean algebraatom in a of $B$ if $a \neq O$ and $a \wedge b = a$ for all $b \in B$ with $b \neq O$. Equivalently, $a$ is an atom of $B$ if there is no $b \in B$ with $b \neq O$ distinct from $a$ such that $O \preceq b \preceq a$.

mathlib `IsAtom` (defines):

> {α : Type u_2} → [inst : Preorder α] → [OrderBot α] → α → Prop

lean_verified: not_applicable

Justification: Judson: a nonzero element with nothing strictly between 0 and it. mathlib IsAtom a : a ne bot and forall b, b < a -> b = bot — exactly this.

verdict: ok
note: 

## 9. `boolean-theorem-distributive-lattice` — proposed: **reformulated** (confidence 0.75)

Textbook:

> A lattice $L$ is distributive if and only if a \vee ( b \wedge c ) = ( a \vee b ) \wedge ( a \vee c ) for all $a, b, c \in L$.

mathlib `sup_inf_left` (boundary):

> (statement text unavailable in extraction data)

lean_verified: not_applicable

Justification: Judson T4: the two distributive laws are equivalent in any lattice. In mathlib DistribLattice assumes one direction and derives the other inside the class construction; no standalone iff theorem in scope. [boundary realization added: The dual distributive law is derivable — mathlib sup_inf_left/inf_

verdict: ok
note: Reformulated is fair. The closer realization of the equivalence is DistribLattice.ofInfSupLe (build a distributive lattice from the other law).

## 10. `term-boolean-series-parallel-circuits` — proposed: **none** (confidence 0.95)

Textbook:

> We can build more complicated electrical circuits out of series and parallel circuits by replacing any switch in the circuit with one of these two fundamental types of circuits. Circuits constructed in this manner are called Circuitseries-parallelseries-parallel circuits.

lean_verified: not_applicable

Justification: Circuit terminology.

verdict: ok
note: 

## 11. `term-boolean-switch` — proposed: **none** (confidence 0.95)

Textbook:

> A switchSwitchdefinition of is a device, located at some point in an electrical circuit, that controls the flow of current through the circuit. Each switch has two possible states: it can be Switchopenopen, and not allow the passage of current through the circuit, or a it can be Switchclosedclosed, and allow the passage of current. These states are mutually exclusive. We require that every switch be in one state or the othera switch cannot be open and closed at the same time. Also, if one switch is always in the same state as another, we will denote both by the same letter; that is, two switch

lean_verified: not_applicable

Justification: Applied circuit content — no mathematical realization in mathlib.

verdict: ok
note: 

## 12. `boolean-theorem-circuit` — proposed: **none** (confidence 0.9)

Textbook:

> The set of all circuits is a Boolean algebra.

lean_verified: not_applicable

Justification: Judson T8: circuit equivalence classes as switching functions — applied content outside mathlib scope.

verdict: ok
note: Arguably mathematics (switching functions Bool^n -> Bool form a Boolean algebra via the Pi instance), but none is defensible for the circuit framing.

## 13. `term-boolean-parallel` — proposed: **none** (confidence 0.95)

Textbook:

> Given two switches, we can construct two fundamental types of circuits. Two switches $a$ and $b$ are in seriesCircuitseries if they make up a circuit of the type that is illustrated in the referenced result. Current can pass between the terminals $A$ and $B$ in a series circuit only if both of the switches $a$ and $b$ are closed. We will denote this combination of switches by $a \wedge b$. Two switches $a$ and $b$ are in parallelCircuitparallel if they form a circuit of the type that appears in the referenced result. In the case of a parallel circuit, current can pass between $A$ and $B$ if ei

lean_verified: not_applicable

Justification: Circuit terminology.

verdict: ok
note: 

## 14. `term-boolean-order-preserving` — proposed: **exact** (confidence 0.9)

Textbook:

> Let $X$ and $Y$ be posets. A map $\phi: X \rightarrow Y$ is order-preserving if $a \preceq b$ implies that $\phi(a) \preceq \phi(b)$. Let $L$ and $M$ be lattices. A map $\psi: L \rightarrow M$ is a lattice homomorphism if $\psi( a \vee b ) = \psi(a) \vee \psi(b)$ and $\psi( a \wedge b ) = \psi(a) \wedge \psi(b)$. Show that every lattice homomorphism is order-preserving, but that it is not the case that every order-preserving homomorphism is a lattice homomorphism.

mathlib `Monotone` (defines):

> (statement text unavailable in extraction data)

lean_verified: not_applicable

Justification: Order-preserving map — Monotone f.

verdict: ok
note: 

## 15. `term-boolean-transitive` — proposed: **reformulated** (confidence 0.6)

Textbook:

> The relation is transitive: if $(a, b) \in P$ and $(b, c) \in P$, then $(a, c) \in P$.

mathlib `IsTrans` (boundary):

> (statement text unavailable in extraction data)

lean_verified: not_applicable

Justification: Transitivity is le_trans, a field of Preorder. No standalone scoped realization. [boundary realization added: Transitivity exists as the IsTrans typeclass family — outside scope (boundary realization).]

verdict: ok
note: 

## 16. `term-boolean-closed` — proposed: **none** (confidence 0.95)

Textbook:

> A switchSwitchdefinition of is a device, located at some point in an electrical circuit, that controls the flow of current through the circuit. Each switch has two possible states: it can be Switchopenopen, and not allow the passage of current through the circuit, or a it can be Switchclosedclosed, and allow the passage of current. These states are mutually exclusive. We require that every switch be in one state or the othera switch cannot be open and closed at the same time. Also, if one switch is always in the same state as another, we will denote both by the same letter; that is, two switch

lean_verified: not_applicable

Justification: Circuit terminology.

verdict: ok
note: 

## 17. `term-boolean-open` — proposed: **none** (confidence 0.95)

Textbook:

> A switchSwitchdefinition of is a device, located at some point in an electrical circuit, that controls the flow of current through the circuit. Each switch has two possible states: it can be Switchopenopen, and not allow the passage of current through the circuit, or a it can be Switchclosedclosed, and allow the passage of current. These states are mutually exclusive. We require that every switch be in one state or the othera switch cannot be open and closed at the same time. Also, if one switch is always in the same state as another, we will denote both by the same letter; that is, two switch

lean_verified: not_applicable

Justification: Circuit terminology — not mathematics in scope.

verdict: ok
note: 

## 18. `term-boolean-lattice` — proposed: **exact** (confidence 0.9)

Textbook:

> On many posets it is possible to define binary operations by using the greatest lower bound and the least upper bound of two elements. A latticeLatticedefinition of is a poset $L$ such that every pair of elements in $L$ has a least upper bound and a greatest lower bound. The least upper bound of $a, b \in L$ is called the joinJoin of $a$ and $b$ and is denoted by $a \vee b$. $a \vee b$ join of $a$ and $b$ The greatest lower bound of $a, b \in L$ is called the meetMeet of $a$ and $b$ and is denoted by $a \wedge b$. $a \wedge b$ meet of $a$ and $b$

mathlib `Lattice` (defines):

> (statement text unavailable in extraction data)

lean_verified: not_applicable

Justification: Judson: poset in which every pair has a lub and a glb. mathlib Lattice is the same content packaged as a typeclass with binary sup/inf.

verdict: ok
note: 

## 19. `term-boolean-power-set` — proposed: **reformulated** (confidence 0.55)

Textbook:

> Let $X$ be any set. We will define the power setPower set of $X$ to be the set of all subsets of $X$. We denote the power set of $X$ by ${\mathcal P}(X)$. For example, let $X = \{ a, b, c \}$. Then ${\mathcal P}(X)$ is the set of all subsets of the set $\{ a, b, c \}$: $& \emptyset & & \{ a \} & & \{ b \} & & \{ c \} &$ $& \{ a, b \} & & \{ a, c\} & &\{ b, c\} & & \{ a, b, c \}. &$ On any power set of a set $X$, set inclusion, $\subset$, is a partial order. We can represent the order on $\{ a, b, c \}$ schematically by a diagram such as the one in the referenced result.

mathlib `Set.powerset` (boundary):

> (statement text unavailable in extraction data)

lean_verified: not_applicable

Justification: Power set in mathlib is Set a itself; Set.powerset is outside the order scope. No single in-scope power-set constructor. [boundary realization added: The power set exists in mathlib as Set.powerset — outside the extracted order scope (boundary realization).]

verdict: ok
note: The order-theoretic realization is really the BooleanAlgebra instance on Set X; Set.powerset (the subsets of a given set) is a reasonable boundary node.

## 20. `term-boolean-largest-element` — proposed: **exact** (confidence 0.85)

Textbook:

> Let us investigate the example of the power set, ${\mathcal P}(X)$, of a set $X$ more closely. The power set is a lattice that is ordered by inclusion. By the definition of the power set, the largest element in ${\mathcal P}(X)$ is $X$ itself and the smallest element is $\emptyset$, the empty set. For any set $A$ in ${\mathcal P}(X)$, we know that $A \cap X = A$ and $A \cup \emptyset = A$. This suggests the following definition for lattices. An element $I$ in a poset $X$ is a largest elementPosetlargest element in if $a \preceq I$ for all $a \in X$. $I$ largest element in a lattice An element 

mathlib `IsGreatest` (defines):

> {α : Type u_1} → [LE α] → Set α → α → Prop

mathlib `OrderTop` (related):

> (statement text unavailable in extraction data)

lean_verified: not_applicable

Justification: Largest element: IsGreatest; as a typeclass on the whole order it is OrderTop.

verdict: ok
note: 

## 21. `term-boolean-supremum` — proposed: **exact** (confidence 0.9)

Textbook:

> Let $Y$ be a subset of a poset $X$. An element $u$ in $X$ is an upper boundUpper bound of $Y$ if $a \preceq u$ for every element $a \in Y$. If $u$ is an upper bound of $Y$ such that $u \preceq v$ for every other upper bound $v$ of $Y$, then $u$ is called a least upper boundLeast upper bound or supremumSupremum of $Y$. An element $l$ in $X$ is said to be a lower boundLower bound of $Y$ if $l \preceq a$ for all $a \in Y$. If $l$ is a lower bound of $Y$ such that $k \preceq l$ for every other lower bound $k$ of $Y$, then $l$ is called a greatest lower boundGreatest lower bound or infimumInfimum o

mathlib `sSup` (defines):

> (statement text unavailable in extraction data)

lean_verified: not_applicable

Justification: The supremum operation — mathlib sSup. Judson uses supremum for the lub itself; same notion, operationalized.

verdict: wrong
note: Judson's supremum is a synonym for least upper bound of a subset of any poset, i.e. IsLUB (already used in item 2). sSup is an operation that exists only in complete lattices (SupSet). Label should be exact -> IsLUB, or reformulated -> sSup.

## 22. `judson-boolean-theorem-1` — proposed: **exact** (confidence 0.95)

Textbook:

> Let $Y$ be a nonempty subset of a poset $X$. If $Y$ has a least upper bound, then $Y$ has a unique least upper bound. If $Y$ has a greatest lower bound, then $Y$ has a unique greatest lower bound.

mathlib `IsLUB.unique` (defines):

> ∀ {α : Type u_1} [inst : PartialOrder α] {s : Set α} {a b : α}, IsLUB s a → IsLUB s b → a = b

lean_verified: not_applicable

Justification: Judson T1: the least upper bound of a subset, if it exists, is unique. IsLUB.unique : IsLUB s a -> IsLUB s b -> a = b is exactly this.

verdict: ok
note: IsLUB.unique covers the lub half; IsGLB.unique is the dual half.

## 23. `judson-boolean-theorem-6` — proposed: **exact** (confidence 0.9)

Textbook:

> Let $B$ be a Boolean algebra. Then $a \vee I = I$ and $a \wedge O = O$ for all $a \in B$. If $a \vee b = a \vee c$ and $a \wedge b = a \wedge c$ for $a, b, c \in B$, then $b = c$. If $a \vee b = I$ and $a \wedge b = O$, then $b = a'$. $(a')'=a$ for all $a \in B$. $I' = O$ and $O' = I$. $(a \vee b)' = a' \wedge b'$ and $(a \wedge b)' = a' \vee b'$ De Morgan's lawsfor Boolean algebras(De Morgan's Laws).

mathlib `compl_sup` (related):

> (statement text unavailable in extraction data)

mathlib `compl_inf` (related):

> ∀ {α : Type u} {x y : α} [inst : BooleanAlgebra α], (x ⊓ y)ᶜ = xᶜ ⊔ yᶜ

lean_verified: not_applicable

Justification: Judson T6: De Morgan laws and involution — compl_sup/compl_inf (De Morgan), compl_compl (involution).

verdict: ok
note: Covers De Morgan and involution; the cancellation clause (a v b = a v c and a ^ b = a ^ c implies b = c) is eq_of_sup_eq_inf_eq in distributive lattices, missing from the realizations.

## 24. `term-boolean-infimum` — proposed: **exact** (confidence 0.9)

Textbook:

> Let $Y$ be a subset of a poset $X$. An element $u$ in $X$ is an upper boundUpper bound of $Y$ if $a \preceq u$ for every element $a \in Y$. If $u$ is an upper bound of $Y$ such that $u \preceq v$ for every other upper bound $v$ of $Y$, then $u$ is called a least upper boundLeast upper bound or supremumSupremum of $Y$. An element $l$ in $X$ is said to be a lower boundLower bound of $Y$ if $l \preceq a$ for all $a \in Y$. If $l$ is a lower bound of $Y$ such that $k \preceq l$ for every other lower bound $k$ of $Y$, then $l$ is called a greatest lower boundGreatest lower bound or infimumInfimum o

mathlib `sInf` (defines):

> (statement text unavailable in extraction data)

lean_verified: not_applicable

Justification: Dual of sSup.

verdict: wrong
note: Same problem as item 21: infimum = greatest lower bound = IsGLB; sInf needs a complete lattice.

## 25. `term-boolean-isomorphism` — proposed: **exact** (confidence 0.9)

Textbook:

> Let $B$ and $C$ be Boolean algebras. A bijective map $\phi: B \rightarrow C$ is an isomorphismBoolean algebraisomorphismIsomorphismof Boolean algebras of Boolean algebras if $\phi( a \vee b ) & = \phi(a) \vee \phi(b)$ $\phi( a \wedge b ) & = \phi(a) \wedge \phi(b)$ for all $a$ and $b$ in $B$.

mathlib `OrderIso` (defines):

> (α : Type u_6) → (β : Type u_7) → [LE α] → [LE β] → Type (max u_6 u_7)

lean_verified: not_applicable

Justification: Order-preserving bijection with order-preserving inverse — OrderIso is exactly the bundled order isomorphism.

verdict: ok
note: For lattices, bijections preserving meet and join are exactly order isomorphisms.

## 26. `term-boolean-boolean-algebra` — proposed: **exact** (confidence 0.95)

Textbook:

> A Boolean algebraBoolean algebradefinition of is a lattice $B$ with a greatest element $I$ and a smallest element $O$ such that $B$ is both distributive and complemented. The power set of $X$, ${\mathcal P}(X)$, is our prototype for a Boolean algebra. As it turns out, it is also one of the most important Boolean algebras. The following theorem allows us to characterize Boolean algebras in terms of the binary relations $\vee$ and $\wedge$ without mention of the fact that a Boolean algebra is a poset.

mathlib `BooleanAlgebra` (defines):

> Type u → Type u

lean_verified: not_applicable

Justification: Complemented distributive lattice — exact match.

verdict: ok
note: 

## 27. `term-boolean-lattice-homomorphism` — proposed: **exact** (confidence 0.9)

Textbook:

> Let $X$ and $Y$ be posets. A map $\phi: X \rightarrow Y$ is order-preserving if $a \preceq b$ implies that $\phi(a) \preceq \phi(b)$. Let $L$ and $M$ be lattices. A map $\psi: L \rightarrow M$ is a lattice homomorphism if $\psi( a \vee b ) = \psi(a) \vee \psi(b)$ and $\psi( a \wedge b ) = \psi(a) \wedge \psi(b)$. Show that every lattice homomorphism is order-preserving, but that it is not the case that every order-preserving homomorphism is a lattice homomorphism.

mathlib `LatticeHom` (defines):

> (α : Type u_6) → (β : Type u_7) → [Lattice α] → [Lattice β] → Type (max u_6 u_7)

lean_verified: not_applicable

Justification: Lattice homomorphism — LatticeHom.

verdict: ok
note: 

## 28. `term-boolean-greatest-lower-bound` — proposed: **exact** (confidence 0.95)

Textbook:

> Let $Y$ be a subset of a poset $X$. An element $u$ in $X$ is an upper boundUpper bound of $Y$ if $a \preceq u$ for every element $a \in Y$. If $u$ is an upper bound of $Y$ such that $u \preceq v$ for every other upper bound $v$ of $Y$, then $u$ is called a least upper boundLeast upper bound or supremumSupremum of $Y$. An element $l$ in $X$ is said to be a lower boundLower bound of $Y$ if $l \preceq a$ for all $a \in Y$. If $l$ is a lower bound of $Y$ such that $k \preceq l$ for every other lower bound $k$ of $Y$, then $l$ is called a greatest lower boundGreatest lower bound or infimumInfimum o

mathlib `IsGLB` (defines):

> {α : Type u_1} → [LE α] → Set α → α → Prop

lean_verified: not_applicable

Justification: Dual.

verdict: ok
note: 

## 29. `term-boolean-lower-bound` — proposed: **exact** (confidence 0.95)

Textbook:

> Let $Y$ be a subset of a poset $X$. An element $u$ in $X$ is an upper boundUpper bound of $Y$ if $a \preceq u$ for every element $a \in Y$. If $u$ is an upper bound of $Y$ such that $u \preceq v$ for every other upper bound $v$ of $Y$, then $u$ is called a least upper boundLeast upper bound or supremumSupremum of $Y$. An element $l$ in $X$ is said to be a lower boundLower bound of $Y$ if $l \preceq a$ for all $a \in Y$. If $l$ is a lower bound of $Y$ such that $k \preceq l$ for every other lower bound $k$ of $Y$, then $l$ is called a greatest lower boundGreatest lower bound or infimumInfimum o

mathlib `lowerBounds` (defines):

> {α : Type u_1} → [LE α] → Set α → Set α

lean_verified: not_applicable

Justification: Dual of upper bound.

verdict: ok
note: 

## 30. `term-boolean-join` — proposed: **exact** (confidence 0.9)

Textbook:

> On many posets it is possible to define binary operations by using the greatest lower bound and the least upper bound of two elements. A latticeLatticedefinition of is a poset $L$ such that every pair of elements in $L$ has a least upper bound and a greatest lower bound. The least upper bound of $a, b \in L$ is called the joinJoin of $a$ and $b$ and is denoted by $a \vee b$. $a \vee b$ join of $a$ and $b$ The greatest lower bound of $a, b \in L$ is called the meetMeet of $a$ and $b$ and is denoted by $a \wedge b$. $a \wedge b$ meet of $a$ and $b$

mathlib `SemilatticeSup` (defines):

> (statement text unavailable in extraction data)

lean_verified: not_applicable

Justification: Join a v b is the binary supremum; mathlib SemilatticeSup axiomatizes exactly a join-semilattice.

verdict: ok
note: Class-for-operation match (SemilatticeSup for the binary join); acceptable, as in earlier samples.

## 31. `term-boolean-antisymmetric` — proposed: **reformulated** (confidence 0.6)

Textbook:

> The relation is antisymmetric: if $(a,b) \in P$ and $(b,a) \in P$, then $a = b$.

mathlib `IsAntisymm` (boundary):

> (statement text unavailable in extraction data)

lean_verified: not_applicable

Justification: Antisymmetry is a field of PartialOrder (le_antisymm), not a standalone scoped declaration. [boundary realization added: Antisymmetry exists as the IsAntisymm typeclass family — outside scope (boundary realization).]

verdict: ok
note: 

## 32. `term-boolean-series` — proposed: **none** (confidence 0.95)

Textbook:

> Given two switches, we can construct two fundamental types of circuits. Two switches $a$ and $b$ are in seriesCircuitseries if they make up a circuit of the type that is illustrated in the referenced result. Current can pass between the terminals $A$ and $B$ in a series circuit only if both of the switches $a$ and $b$ are closed. We will denote this combination of switches by $a \wedge b$. Two switches $a$ and $b$ are in parallelCircuitparallel if they form a circuit of the type that appears in the referenced result. In the case of a parallel circuit, current can pass between $A$ and $B$ if ei

lean_verified: not_applicable

Justification: Circuit terminology.

verdict: ok
note: 

## 33. `term-boolean-complemented` — proposed: **exact** (confidence 0.9)

Textbook:

> Let $A$ be in ${\mathcal P}(X)$. Recall that the complement of $A$ is A' = X \setminus A = \{ x: x \in X \text{ and } x \notin A \}. We know that $A \cup A' = X$ and $A \cap A' = \emptyset$. We can generalize this example for lattices. A lattice $L$ with a largest element $I$ and a smallest element $O$ is complementedLatticecompleted if for each $a \in L$, there exists an $a'$ such that $a \vee a' = I$ and $a \wedge a' = O$. $a'$ complement of $a$ in a lattice

mathlib `ComplementedLattice` (defines):

> (statement text unavailable in extraction data)

lean_verified: not_applicable

Justification: Judson: lattice with 0,1 in which every x has y with x v y = 1 and x ^ y = 0. mathlib ComplementedLattice is exactly existence of complements.

verdict: ok
note: 

## 34. `term-boolean-distributive` — proposed: **exact** (confidence 0.95)

Textbook:

> In a lattice $L$, the binary operations $\vee$ and $\wedge$ satisfy commutative and associative laws; however, they need not satisfy the distributive law a \wedge ( b \vee c ) = (a \wedge b ) \vee ( a \wedge c ); however, in ${\mathcal P}(X)$ the distributive law is satisfied since A \cap ( B \cup C ) = (A \cap B ) \cup ( A \cap C ) for $A, B, C \in {\mathcal P}(X)$. We will say that a lattice $L$ is distributiveLatticedistributive if the following distributive law holds: a \wedge ( b \vee c ) = (a \wedge b ) \vee ( a \wedge c ) for all $a, b, c \in L$.

mathlib `DistribLattice` (defines):

> (statement text unavailable in extraction data)

lean_verified: not_applicable

Justification: Distributive lattice — exact match.

verdict: ok
note: 

## 35. `term-boolean-meet` — proposed: **exact** (confidence 0.9)

Textbook:

> On many posets it is possible to define binary operations by using the greatest lower bound and the least upper bound of two elements. A latticeLatticedefinition of is a poset $L$ such that every pair of elements in $L$ has a least upper bound and a greatest lower bound. The least upper bound of $a, b \in L$ is called the joinJoin of $a$ and $b$ and is denoted by $a \vee b$. $a \vee b$ join of $a$ and $b$ The greatest lower bound of $a, b \in L$ is called the meetMeet of $a$ and $b$ and is denoted by $a \wedge b$. $a \wedge b$ meet of $a$ and $b$

mathlib `SemilatticeInf` (defines):

> (statement text unavailable in extraction data)

lean_verified: not_applicable

Justification: Dual — meet; SemilatticeInf.

verdict: ok
note: 

## 36. `term-boolean-upper-bound` — proposed: **exact** (confidence 0.95)

Textbook:

> Let $Y$ be a subset of a poset $X$. An element $u$ in $X$ is an upper boundUpper bound of $Y$ if $a \preceq u$ for every element $a \in Y$. If $u$ is an upper bound of $Y$ such that $u \preceq v$ for every other upper bound $v$ of $Y$, then $u$ is called a least upper boundLeast upper bound or supremumSupremum of $Y$. An element $l$ in $X$ is said to be a lower boundLower bound of $Y$ if $l \preceq a$ for all $a \in Y$. If $l$ is a lower bound of $Y$ such that $k \preceq l$ for every other lower bound $k$ of $Y$, then $l$ is called a greatest lower boundGreatest lower bound or infimumInfimum o

mathlib `upperBounds` (defines):

> {α : Type u_1} → [LE α] → Set α → Set α

lean_verified: not_applicable

Justification: Judson: b is an upper bound for A if a <= b for all a in A. mathlib upperBounds s is exactly the set of such elements.

verdict: ok
note: 

## 37. `term-boolean-boolean` — proposed: **none** (confidence 0.9)

Textbook:

> A BooleanBoolean functionFunctionBoolean or switching function on $n$ variablesSwitching functionFunctionswitching is a map $f: \{O, I\}^n \rightarrow \{ 0, I\}$. A Boolean polynomial is a special type of Boolean function: it is any type of Boolean expression formed from a finite combination of variables $x_1, \ldots, x_n$ together with $O$ and $I$, using the operations $\vee$, $\wedge$, and $'$. The values of the functions are defined in the referenced result. Write a program to evaluate Boolean polynomials.

lean_verified: not_applicable

Justification: Bare adjective — no independent mathematical content to realize.

verdict: unsure
note: Extraction artifact: the 'Boolean' term comes from 'Boolean or switching function', which is real mathematics (Bool^n -> Bool). Should have merged into the switching-function concept rather than be labelled none.

## 38. `term-boolean-totally-ordered-set` — proposed: **exact** (confidence 0.95)

Textbook:

> Let $X$ be a poset such that for every $a$ and $b$ in $X$, either $a \preceq b$ or $b \preceq a$. Then $X$ is said to be a totally ordered set. Is $a \mid b$ a total order on ${\mathbb N}$? Prove that ${\mathbb N}$, ${\mathbb Z}$, ${\mathbb Q}$, and ${\mathbb R}$ are totally ordered sets under the usual ordering $\leq$.

mathlib `LinearOrder` (defines):

> (statement text unavailable in extraction data)

lean_verified: not_applicable

Justification: Totally ordered set — mathlib LinearOrder.

verdict: ok
note: 

## 39. `lemma-atoms` — proposed: **reformulated** (confidence 0.8)

Textbook:

> Let $b \in B$ and $a_1, \ldots, a_n$ be the atoms of $B$ such that $a_i \preceq b$. Then $b = a_1 \vee \cdots \vee a_n$. Furthermore, if $a, a_1, \ldots, a_n$ are atoms of $B$ such that $a \preceq b$, $a_i \preceq b$, and $b = a \vee a_1 \vee \cdots \vee a_n$, then $a = a_i$ for some $i = 1, \ldots, n$.

mathlib `BooleanAlgebra.eq_iff_atom_le_iff` (related):

> ∀ {α : Type u_4} [inst : BooleanAlgebra α] [IsAtomic α] {x y : α}, x = y ↔ ∀ (a : α), IsAtom a → (a ≤ x ↔ a ≤ y)

lean_verified: not_applicable

Justification: Judson L5: every element of a finite Boolean algebra is the join of the atoms below it. mathlib has eq_iff_atom_le_iff and CompleteAtomicBooleanAlgebra decomposition machinery, but the finite join-of-atoms statement is not a single scoped lemma.

verdict: ok
note: Reformulated is fair, but the exact content is in scope: CompleteAtomicBooleanAlgebra.toSetOfIsAtom has inverse S -> sSup S, and eq_setOfPred_le_sSup_and_isAtom (Order/Atoms.lean). A finite Boolean algebra is atomic (Finite.to_isAtomic).

## 40. `boolean-theorem-partial-order` — proposed: **reformulated** (confidence 0.8)

Textbook:

> Let $L$ be a nonempty set with two binary operations $\vee$ and $\wedge$ satisfying the commutative, associative, idempotent, and absorption laws. We can define a partial order on $L$ by $a \preceq b$ if $a \vee b = b$. Furthermore, $L$ is a lattice with respect to $\preceq$ if for all $a, b \in L$, we define the least upper bound and greatest lower bound of $a$ and $b$ by $a \vee b$ and $a \wedge b$, respectively.

mathlib `SemilatticeSup` (related):

> (statement text unavailable in extraction data)

lean_verified: not_applicable

Justification: Judson T3: a set with commutative idempotent operations satisfying absorption becomes a lattice via a <= b iff a v b = b. mathlib builds it the other way: SemilatticeSup DEFINES le as sup_eq — the same construction, but the converse direction is not a single theorem.

verdict: wrong
note: Lattice.mk' (Mathlib/Order/Lattice.lean line 206, in the extracted order nodes) is exactly Judson T3: a type with two commutative, associative, absorptive operations is a lattice. Missed exact counterpart; the SemilatticeSup realization is only related.
