# Alignment review sample — order theory v2 (Brief 10)

Reviewed by Claude Opus 5.5 (a different model from the one that made the alignments; not a human review). Claims checked against data/mathlib_order/nodes.jsonl and the pinned mathlib source.

Review sample over alignment/order v2, which incorporates the A3 absence-claim
protocol corrections (Judson Thm 7 -> CompleteAtomicBooleanAlgebra.toSetOfIsAtom,
Lemma 2 -> IsAtom.inf_eq_bot_of_ne, Thm 3 -> Lattice.mk', IsLUB/IsGLB supremum fixes).

alignment-sha256: af27de264606843c7e3307780434dda3de68de7d2a05f822b24c93c53cdf15c5
seed: 20261217

40 alignments drawn by seeded random. Selection rule: ALL 14 result-level
concepts in the alignment (100% inclusion), plus 26 term-level concepts stratified
across labels. NOTE: the brief asked for at least 20 theorem/lemma-level items; the
order-chapter extraction yields only 14 result-level concepts in total, so the
maximum possible inclusion was used and the shortfall is documented here and in
findings-10.
Fill in the `verdict:` line with `ok`, `wrong`, or `unsure`. Verdicts are blank.

## 1. `term-boolean-relation` — proposed: **reformulated** (confidence 0.6)

kind: term | lean_verified: not_applicable

Textbook:

> We begin the study of lattices and Boolean algebras by generalizing the idea of inequality. Recall that a relation on a set $X$ is a subset of $X \times X$. A relation $P$ on $X$ is called a partial orderPartial order of $X$ if it satisfies the following axioms. The relation is reflexive: $(a, a) \in P$ for all $a \in X$. The relation is antisymmetric: if $(a,b) \in P$ and $(b,a) \in P$, then $a = b$. The relation is transitive: if $(a, b) \in P$ and $(b, c) \in P$, then $(a, c) \in P$. We will usually write $a \preceq b$ to mean $(a, b) \in P$ unless some symbol is naturally associated with a

mathlib `Rel` (boundary):

> (statement unavailable in extraction data)

Justification: A binary relation in mathlib is `Rel a a : a -> a -> Prop` — the curried function type, with no single typeclass realization in the order scope. Boundary-level concept. Realization recorded at boundary level per the justification. [A3 protocol: no absence claim made — the curried function type exists in core mathlib]

verdict: ok
note: 

## 2. `term-boolean-power-set` — proposed: **reformulated** (confidence 0.55)

kind: term | lean_verified: not_applicable

Textbook:

> Let $X$ be any set. We will define the power setPower set of $X$ to be the set of all subsets of $X$. We denote the power set of $X$ by ${\mathcal P}(X)$. For example, let $X = \{ a, b, c \}$. Then ${\mathcal P}(X)$ is the set of all subsets of the set $\{ a, b, c \}$: $& \emptyset & & \{ a \} & & \{ b \} & & \{ c \} &$ $& \{ a, b \} & & \{ a, c\} & &\{ b, c\} & & \{ a, b, c \}. &$ On any power set of a set $X$, set inclusion, $\subset$, is a partial order. We can represent the order on $\{ a, b, c \}$ schematically by a diagram such as the one in the referenced result.

mathlib `Set.powerset` (boundary):

> (statement unavailable in extraction data)

Justification: Power set in mathlib is Set a itself; Set.powerset is outside the order scope. No single in-scope power-set constructor. [boundary realization added: The power set exists in mathlib as Set.powerset — outside the extracted order scope (boundary realization).]

verdict: ok
note: 

## 3. `term-boolean-largest-element` — proposed: **exact** (confidence 0.85)

kind: term | lean_verified: not_applicable

Textbook:

> Let us investigate the example of the power set, ${\mathcal P}(X)$, of a set $X$ more closely. The power set is a lattice that is ordered by inclusion. By the definition of the power set, the largest element in ${\mathcal P}(X)$ is $X$ itself and the smallest element is $\emptyset$, the empty set. For any set $A$ in ${\mathcal P}(X)$, we know that $A \cap X = A$ and $A \cup \emptyset = A$. This suggests the following definition for lattices. An element $I$ in a poset $X$ is a largest elementPosetlargest element in if $a \preceq I$ for all $a \in X$. $I$ largest element in a lattice An element 

mathlib `IsGreatest` (defines):

> {α : Type u_1} → [LE α] → Set α → α → Prop

mathlib `OrderTop` (related):

> (statement unavailable in extraction data)

Justification: Largest element: IsGreatest; as a typeclass on the whole order it is OrderTop.

verdict: ok
note: 

## 4. `judson-boolean-theorem-5` — proposed: **reformulated** (confidence 0.7)

kind: result | lean_verified: not_applicable

Textbook:

> A set $B$ is a Boolean algebra if and only if there exist binary operations $\vee$ and $\wedge$ on $B$ satisfying the following axioms. $a \vee b = b \vee a$ and $a \wedge b = b \wedge a$ for $a, b \in B$. $a \vee ( b \vee c) = (a \vee b) \vee c$ and $a \wedge ( b \wedge c) = (a \wedge b) \wedge c$ for $a, b, c \in B$. $a \wedge ( b \vee c ) = (a \wedge b ) \vee ( a \wedge c )$ and $a \vee ( b \wedge c ) = (a \vee b ) \wedge ( a \vee c )$ for $a, b, c \in B$. There exist elements $I$ and $O$ such that $a \vee O = a$ and $a \wedge I = a$ for all $a \in B$. For every $a \in B$ there exists an $a

mathlib `BooleanAlgebra.mk` (partial):

> {α : Type u} →   [toDistribLattice : DistribLattice α] →     [toCompl : Compl α] →       [toSDiff : SDiff α] →         [toHImp : HImp α] →           [toTop : Top α] →             [toBot : Bot α] →               (∀ (x : α), x ⊓ xᶜ ≤ ⊥) →                 (∀ (x : α), ⊤ ≤ x ⊔ xᶜ) →                   (∀ (a : α), a ≤ ⊤) →                     (∀ (a : α), ⊥ ≤ a) →                       autoParam (∀ (x y :

Justification: Judson T5: equivalent axiomatizations of Boolean algebras. mathlib fixes one axiomatization; no comparison theorem. [A3-008]

verdict: ok
note: Reformulated is fair: Judson T5 is a Huntington-style axiom system; mathlib builds BooleanAlgebra from a complemented distributive lattice.

## 5. `term-boolean-transitive` — proposed: **reformulated** (confidence 0.6)

kind: term | lean_verified: not_applicable

Textbook:

> The relation is transitive: if $(a, b) \in P$ and $(b, c) \in P$, then $(a, c) \in P$.

mathlib `IsTrans` (boundary):

> (statement unavailable in extraction data)

Justification: Transitivity is le_trans, a projection of Preorder, and the IsTrans typeclass family outside the extracted scope; represented here by its boundary realization. Reworded in v2 final: positive form, no absence claim.

verdict: ok
note: 

## 6. `term-boolean-parallel` — proposed: **none** (confidence 0.95)

kind: term | lean_verified: not_applicable

Textbook:

> Given two switches, we can construct two fundamental types of circuits. Two switches $a$ and $b$ are in seriesCircuitseries if they make up a circuit of the type that is illustrated in the referenced result. Current can pass between the terminals $A$ and $B$ in a series circuit only if both of the switches $a$ and $b$ are closed. We will denote this combination of switches by $a \wedge b$. Two switches $a$ and $b$ are in parallelCircuitparallel if they form a circuit of the type that appears in the referenced result. In the case of a parallel circuit, current can pass between $A$ and $B$ if ei

Justification: Circuit terminology.

verdict: ok
note: 

## 7. `boolean-lemma-partial-order-equivalence` — proposed: **reformulated** (confidence 0.75)

kind: result | lean_verified: not_applicable

Textbook:

> Let $B$ be a Boolean algebra and $a, b \in B$. The following statements are equivalent. $a \preceq b$. $a \wedge b' = O$. $a' \vee b = I$.

mathlib `inf_eq_left` (partial):

> (statement unavailable in extraction data)

mathlib `sup_eq_right` (partial):

> (statement unavailable in extraction data)

Justification: Judson L3: x <= y iff x ^ y = x iff x v y = y. These are general lattice facts inf_eq_left/sup_eq_right — present but as lattice lemmas, not Boolean-specific. Realizations recorded: the general lattice lemmas inf_eq_left / sup_eq_right.

verdict: wrong
note: Judson L3 is the complement characterization: a <= b iff a ^ b' = O iff a' v b = I. The realizations (inf_eq_left, sup_eq_right) and the justification describe a different statement (x <= y iff x ^ y = x). The right counterparts are disjoint_compl_right_iff (Disjoint x yᶜ ↔ x ≤ y, Order/BooleanAlgebra/Basic.lean line 565) and its codisjoint dual.

## 8. `boolean-theorem-distributive-lattice` — proposed: **reformulated** (confidence 0.75)

kind: result | lean_verified: not_applicable

Textbook:

> A lattice $L$ is distributive if and only if a \vee ( b \wedge c ) = ( a \vee b ) \wedge ( a \vee c ) for all $a, b, c \in L$.

mathlib `sup_inf_left` (boundary):

> (statement unavailable in extraction data)

Justification: Judson T4: the two distributive laws are equivalent in any lattice. In mathlib DistribLattice assumes one direction and derives the other inside the class construction (sup_inf_left and its dual); the equivalence is represented through the class itself rather than a standalone iff in the extracted scope. Reworded in v2 final: positive form, no absence claim.

verdict: ok
note: 

## 9. `boolean-lemma-zero-vee` — proposed: **exact** (confidence 0.9)

kind: result | lean_verified: not_applicable

Textbook:

> Let $a$ and $b$ be atoms in a finite Boolean algebra $B$ such that $a \neq b$. Then $a \wedge b = O$.

mathlib `IsAtom.inf_eq_bot_of_ne` (primary):

> ∀ {α : Type u_2} [inst : SemilatticeInf α] [inst_1 : OrderBot α] {a b : α}, IsAtom a → IsAtom b → a ≠ b → a ⊓ b = ⊥

Justification: Corrected in v2 (A3-003): Judson L2 (distinct atoms meet to zero) is exactly IsAtom.inf_eq_bot_of_ne (Order/Atoms.lean:235), in the project extraction.

verdict: ok
note: Correct after the Brief 9 fix.

## 10. `term-boolean-antisymmetric` — proposed: **reformulated** (confidence 0.6)

kind: term | lean_verified: not_applicable

Textbook:

> The relation is antisymmetric: if $(a,b) \in P$ and $(b,a) \in P$, then $a = b$.

mathlib `IsAntisymm` (boundary):

> (statement unavailable in extraction data)

Justification: Antisymmetry is a field of PartialOrder (le_antisymm), not a standalone scoped declaration. [boundary realization added: Antisymmetry exists as the IsAntisymm typeclass family — outside scope (boundary realization).]

verdict: ok
note: 

## 11. `boolean-theorem-classification-boolean-algebra` — proposed: **more_general** (confidence 0.9)

kind: result | lean_verified: not_applicable

Textbook:

> Let $B$ be a finite Boolean algebra. Then there exists a set $X$ such that $B$ is isomorphic to ${\mathcal P}(X)$.

mathlib `CompleteAtomicBooleanAlgebra.toSetOfIsAtom` (primary):

> {α : Type u_4} → [inst : CompleteAtomicBooleanAlgebra α] → α ≃o Set { a // IsAtom a }

mathlib `Fintype.toCompleteAtomicBooleanAlgebra` (supporting):

> (statement unavailable in extraction data)

Justification: Corrected in v2 (A3-001): the v1 claim of absence was false. CompleteAtomicBooleanAlgebra.toSetOfIsAtom (Order/Atoms.lean:584) is the order-iso onto the power set of atoms, strictly more general (no finiteness needed); the finite case follows via Fintype.toCompleteAtomicBooleanAlgebra (Data/Fintype/Order.lean:137). Both pinned; the first is in the project extraction.

verdict: ok
note: Correct after the Brief 9 fix.

## 12. `judson-boolean-lemma-4` — proposed: **exact** (confidence 0.9)

kind: result | lean_verified: not_applicable

Textbook:

> Let $B$ be a Boolean algebra and $b$ and $c$ be elements in $B$ such that $b \not\preceq c$. Then there exists an atom $a \in B$ such that $a \preceq b$ and $a \not\preceq c$.

mathlib `BooleanAlgebra.le_iff_atom_le_imp` (defines):

> ∀ {α : Type u_4} [inst : BooleanAlgebra α] [IsAtomic α] {x y : α}, x ≤ y ↔ ∀ (a : α), IsAtom a → a ≤ x → a ≤ y

Justification: Judson L4: x <= y iff every atom below x is below y. mathlib BooleanAlgebra.le_iff_atom_le_imp is exactly this.

verdict: unsure
note: Same as Brief 9: Judson's lemma needs finiteness; mathlib's le_iff_atom_le_imp assumes IsAtomic. Label should be more_general.

## 13. `term-boolean-atom` — proposed: **exact** (confidence 0.9)

kind: term | lean_verified: not_applicable

Textbook:

> We will show that any finite Boolean algebra is isomorphic to the Boolean algebra obtained by taking the power set of some finite set $X$. We will need a few lemmas and definitions before we prove this result. Let $B$ be a finite Boolean algebra. An element $a \in B$ is an atomAtomBoolean algebraatom in a of $B$ if $a \neq O$ and $a \wedge b = a$ for all $b \in B$ with $b \neq O$. Equivalently, $a$ is an atom of $B$ if there is no $b \in B$ with $b \neq O$ distinct from $a$ such that $O \preceq b \preceq a$.

mathlib `IsAtom` (defines):

> {α : Type u_2} → [inst : Preorder α] → [OrderBot α] → α → Prop

Justification: Judson: a nonzero element with nothing strictly between 0 and it. mathlib IsAtom a : a ne bot and forall b, b < a -> b = bot — exactly this.

verdict: ok
note: 

## 14. `term-boolean-boolean` — proposed: **none** (confidence 0.9)

kind: term | lean_verified: not_applicable

Textbook:

> A BooleanBoolean functionFunctionBoolean or switching function on $n$ variablesSwitching functionFunctionswitching is a map $f: \{O, I\}^n \rightarrow \{ 0, I\}$. A Boolean polynomial is a special type of Boolean function: it is any type of Boolean expression formed from a finite combination of variables $x_1, \ldots, x_n$ together with $O$ and $I$, using the operations $\vee$, $\wedge$, and $'$. The values of the functions are defined in the referenced result. Write a program to evaluate Boolean polynomials.

Justification: Bare adjective — no independent mathematical content to realize.

verdict: unsure
note: Same as Brief 9: extraction fragment of 'Boolean function', which is real mathematics (Bool^n -> Bool). Should merge into the switching-function concept.

## 15. `judson-boolean-lemma-1` — proposed: **reformulated** (confidence 0.85)

kind: result | lean_verified: not_applicable

Textbook:

> Let $B$ be a finite Boolean algebra. If $b$ is a element of $B$ with $b \neq O$, then there is an atom $a$ in $B$ such that $a \preceq b$.

mathlib `IsAtomic.exists_atom` (related):

> ∀ (α : Type u_2) [inst : PartialOrder α] [inst_1 : OrderBot α] [Nontrivial α] [IsAtomic α], ∃ a, IsAtom a

mathlib `Finite.to_isAtomic` (related):

> ∀ {α : Type u_1} [inst : PartialOrder α] [inst_1 : OrderBot α] [Finite α], IsAtomic α

Justification: Judson L1: in a finite Boolean algebra every nonzero b has an atom below it. mathlib: IsAtomic.eq_bot_or_exists_atom_le is the general statement; Finite.to_isAtomic gives atomicity of finite orders. Composition matches but no single finite-BA lemma.

verdict: ok
note: 

## 16. `term-boolean-closed` — proposed: **none** (confidence 0.95)

kind: term | lean_verified: not_applicable

Textbook:

> A switchSwitchdefinition of is a device, located at some point in an electrical circuit, that controls the flow of current through the circuit. Each switch has two possible states: it can be Switchopenopen, and not allow the passage of current through the circuit, or a it can be Switchclosedclosed, and allow the passage of current. These states are mutually exclusive. We require that every switch be in one state or the othera switch cannot be open and closed at the same time. Also, if one switch is always in the same state as another, we will denote both by the same letter; that is, two switch

Justification: Circuit terminology.

verdict: ok
note: 

## 17. `term-boolean-poset` — proposed: **exact** (confidence 0.9)

kind: term | lean_verified: not_applicable

Textbook:

> We begin the study of lattices and Boolean algebras by generalizing the idea of inequality. Recall that a relation on a set $X$ is a subset of $X \times X$. A relation $P$ on $X$ is called a partial orderPartial order of $X$ if it satisfies the following axioms. The relation is reflexive: $(a, a) \in P$ for all $a \in X$. The relation is antisymmetric: if $(a,b) \in P$ and $(b,a) \in P$, then $a = b$. The relation is transitive: if $(a, b) \in P$ and $(b, c) \in P$, then $(a, c) \in P$. We will usually write $a \preceq b$ to mean $(a, b) \in P$ unless some symbol is naturally associated with a

mathlib `PartialOrder` (defines):

> (statement unavailable in extraction data)

Justification: Synonym — same realization.

verdict: ok
note: 

## 18. `boolean-theorem-circuit` — proposed: **none** (confidence 0.9)

kind: result | lean_verified: not_applicable

Textbook:

> The set of all circuits is a Boolean algebra.

Justification: Judson T8: circuit equivalence classes as switching functions — applied content outside mathlib scope.

verdict: ok
note: 

## 19. `judson-boolean-theorem-2` — proposed: **exact** (confidence 0.9)

kind: result | lean_verified: not_applicable

Textbook:

> If $L$ is a lattice, then the binary operations $\vee$ and $\wedge$ satisfy the following properties for $a, b, c \in L$. Commutative laws: $a \vee b = b \vee a$ and $a \wedge b = b \wedge a$. Associative laws: $a \vee ( b \vee c) = (a \vee b) \vee c$ and $a \wedge (b \wedge c) = (a \wedge b) \wedge c$. Idempotent laws: $a \vee a = a$ and $a \wedge a = a$. Absorption laws: $a \vee (a \wedge b) = a$ and $a \wedge ( a \vee b ) =a$.

mathlib `sup_comm` (related):

> (statement unavailable in extraction data)

mathlib `sup_assoc` (related):

> (statement unavailable in extraction data)

Justification: Judson T2: lattice laws — commutativity, associativity, idempotence, absorption. All are theorems of mathlib lattices: sup_comm/inf_comm, sup_assoc/inf_assoc, sup_idem/inf_idem, inf_sup_self/sup_inf_self.

verdict: ok
note: 

## 20. `term-boolean-partial-order` — proposed: **exact** (confidence 0.95)

kind: term | lean_verified: not_applicable

Textbook:

> We begin the study of lattices and Boolean algebras by generalizing the idea of inequality. Recall that a relation on a set $X$ is a subset of $X \times X$. A relation $P$ on $X$ is called a partial orderPartial order of $X$ if it satisfies the following axioms. The relation is reflexive: $(a, a) \in P$ for all $a \in X$. The relation is antisymmetric: if $(a,b) \in P$ and $(b,a) \in P$, then $a = b$. The relation is transitive: if $(a, b) \in P$ and $(b, c) \in P$, then $(a, c) \in P$. We will usually write $a \preceq b$ to mean $(a, b) \in P$ unless some symbol is naturally associated with a

mathlib `PartialOrder` (defines):

> (statement unavailable in extraction data)

Justification: Judson: reflexive, antisymmetric, transitive relation. mathlib PartialOrder bundles exactly these (extends Preorder with antisymmetry).

verdict: ok
note: 

## 21. `judson-boolean-corollary-1` — proposed: **reformulated** (confidence 0.75)

kind: result | lean_verified: not_applicable

Textbook:

> The order of any finite Boolean algebra must be $2^n$ for some positive integer $n$.

mathlib `Fintype.card_set` (supporting):

> (statement unavailable in extraction data)

Justification: Corrected in v2 (A3-002): not absent; follows from the classification iso composed with Fintype.card_set. No standalone corollary, hence reformulated rather than exact.

verdict: ok
note: 

## 22. `term-boolean-switch` — proposed: **none** (confidence 0.95)

kind: term | lean_verified: not_applicable

Textbook:

> A switchSwitchdefinition of is a device, located at some point in an electrical circuit, that controls the flow of current through the circuit. Each switch has two possible states: it can be Switchopenopen, and not allow the passage of current through the circuit, or a it can be Switchclosedclosed, and allow the passage of current. These states are mutually exclusive. We require that every switch be in one state or the othera switch cannot be open and closed at the same time. Also, if one switch is always in the same state as another, we will denote both by the same letter; that is, two switch

Justification: Applied circuit content — no mathematical realization in mathlib.

verdict: ok
note: 

## 23. `lemma-atoms` — proposed: **reformulated** (confidence 0.8)

kind: result | lean_verified: not_applicable

Textbook:

> Let $b \in B$ and $a_1, \ldots, a_n$ be the atoms of $B$ such that $a_i \preceq b$. Then $b = a_1 \vee \cdots \vee a_n$. Furthermore, if $a, a_1, \ldots, a_n$ are atoms of $B$ such that $a \preceq b$, $a_i \preceq b$, and $b = a \vee a_1 \vee \cdots \vee a_n$, then $a = a_i$ for some $i = 1, \ldots, n$.

mathlib `CompleteAtomicBooleanAlgebra.toSetOfIsAtom` (supporting):

> {α : Type u_4} → [inst : CompleteAtomicBooleanAlgebra α] → α ≃o Set { a // IsAtom a }

Justification: A3-006 (substantiated as stated, narrowly): no single scoped lemma of the form x = sup of atoms below x, but the decomposition exists through the toSetOfIsAtom iso machinery; reformulated is the honest label.

verdict: wrong
note: A3-006 is wrong. sSup_atoms_le_eq (Order/Atoms.lean line 522, in data/mathlib_order/nodes.jsonl) is exactly the single scoped lemma: sSup {a | IsAtom a ∧ a ≤ b} = b, for atomistic complete lattices. Label should be more_general with that realization. The absence protocol substantiated a false absence.

## 24. `term-boolean-switching-function-on-n-variables` — proposed: **reformulated** (confidence 0.65)

kind: term | lean_verified: not_applicable

Textbook:

> A BooleanBoolean functionFunctionBoolean or switching function on $n$ variablesSwitching functionFunctionswitching is a map $f: \{O, I\}^n \rightarrow \{ 0, I\}$. A Boolean polynomial is a special type of Boolean function: it is any type of Boolean expression formed from a finite combination of variables $x_1, \ldots, x_n$ together with $O$ and $I$, using the operations $\vee$, $\wedge$, and $'$. The values of the functions are defined in the referenced result. Write a program to evaluate Boolean polynomials.

mathlib `Bool` (boundary):

> (statement unavailable in extraction data)

Justification: A switching function is a Boolean function Bool^n -> Bool — exists as a type but not as a named concept in scope. Realization at boundary level: the function type Bool^n -> Bool exists without a scoped name.

verdict: ok
note: 

## 25. `term-boolean-order-preserving` — proposed: **exact** (confidence 0.9)

kind: term | lean_verified: not_applicable

Textbook:

> Let $X$ and $Y$ be posets. A map $\phi: X \rightarrow Y$ is order-preserving if $a \preceq b$ implies that $\phi(a) \preceq \phi(b)$. Let $L$ and $M$ be lattices. A map $\psi: L \rightarrow M$ is a lattice homomorphism if $\psi( a \vee b ) = \psi(a) \vee \psi(b)$ and $\psi( a \wedge b ) = \psi(a) \wedge \psi(b)$. Show that every lattice homomorphism is order-preserving, but that it is not the case that every order-preserving homomorphism is a lattice homomorphism.

mathlib `Monotone` (defines):

> (statement unavailable in extraction data)

Justification: Order-preserving map — Monotone f.

verdict: ok
note: 

## 26. `term-boolean-lattice-homomorphism` — proposed: **exact** (confidence 0.9)

kind: term | lean_verified: not_applicable

Textbook:

> Let $X$ and $Y$ be posets. A map $\phi: X \rightarrow Y$ is order-preserving if $a \preceq b$ implies that $\phi(a) \preceq \phi(b)$. Let $L$ and $M$ be lattices. A map $\psi: L \rightarrow M$ is a lattice homomorphism if $\psi( a \vee b ) = \psi(a) \vee \psi(b)$ and $\psi( a \wedge b ) = \psi(a) \wedge \psi(b)$. Show that every lattice homomorphism is order-preserving, but that it is not the case that every order-preserving homomorphism is a lattice homomorphism.

mathlib `LatticeHom` (defines):

> (α : Type u_6) → (β : Type u_7) → [Lattice α] → [Lattice β] → Type (max u_6 u_7)

Justification: Lattice homomorphism — LatticeHom.

verdict: ok
note: 

## 27. `term-boolean-upper-bound` — proposed: **exact** (confidence 0.95)

kind: term | lean_verified: not_applicable

Textbook:

> Let $Y$ be a subset of a poset $X$. An element $u$ in $X$ is an upper boundUpper bound of $Y$ if $a \preceq u$ for every element $a \in Y$. If $u$ is an upper bound of $Y$ such that $u \preceq v$ for every other upper bound $v$ of $Y$, then $u$ is called a least upper boundLeast upper bound or supremumSupremum of $Y$. An element $l$ in $X$ is said to be a lower boundLower bound of $Y$ if $l \preceq a$ for all $a \in Y$. If $l$ is a lower bound of $Y$ such that $k \preceq l$ for every other lower bound $k$ of $Y$, then $l$ is called a greatest lower boundGreatest lower bound or infimumInfimum o

mathlib `upperBounds` (defines):

> {α : Type u_1} → [LE α] → Set α → Set α

Justification: Judson: b is an upper bound for A if a <= b for all a in A. mathlib upperBounds s is exactly the set of such elements.

verdict: ok
note: 

## 28. `term-boolean-isomorphism` — proposed: **exact** (confidence 0.9)

kind: term | lean_verified: not_applicable

Textbook:

> Let $B$ and $C$ be Boolean algebras. A bijective map $\phi: B \rightarrow C$ is an isomorphismBoolean algebraisomorphismIsomorphismof Boolean algebras of Boolean algebras if $\phi( a \vee b ) & = \phi(a) \vee \phi(b)$ $\phi( a \wedge b ) & = \phi(a) \wedge \phi(b)$ for all $a$ and $b$ in $B$.

mathlib `OrderIso` (defines):

> (α : Type u_6) → (β : Type u_7) → [LE α] → [LE β] → Type (max u_6 u_7)

Justification: Order-preserving bijection with order-preserving inverse — OrderIso is exactly the bundled order isomorphism.

verdict: ok
note: 

## 29. `term-boolean-partially-ordered-set` — proposed: **exact** (confidence 0.9)

kind: term | lean_verified: not_applicable

Textbook:

> We begin the study of lattices and Boolean algebras by generalizing the idea of inequality. Recall that a relation on a set $X$ is a subset of $X \times X$. A relation $P$ on $X$ is called a partial orderPartial order of $X$ if it satisfies the following axioms. The relation is reflexive: $(a, a) \in P$ for all $a \in X$. The relation is antisymmetric: if $(a,b) \in P$ and $(b,a) \in P$, then $a = b$. The relation is transitive: if $(a, b) \in P$ and $(b, c) \in P$, then $(a, c) \in P$. We will usually write $a \preceq b$ to mean $(a, b) \in P$ unless some symbol is naturally associated with a

mathlib `PartialOrder` (defines):

> (statement unavailable in extraction data)

Justification: Synonym of partial order — same realization.

verdict: ok
note: 

## 30. `term-boolean-smallest-element` — proposed: **exact** (confidence 0.85)

kind: term | lean_verified: not_applicable

Textbook:

> Let us investigate the example of the power set, ${\mathcal P}(X)$, of a set $X$ more closely. The power set is a lattice that is ordered by inclusion. By the definition of the power set, the largest element in ${\mathcal P}(X)$ is $X$ itself and the smallest element is $\emptyset$, the empty set. For any set $A$ in ${\mathcal P}(X)$, we know that $A \cap X = A$ and $A \cup \emptyset = A$. This suggests the following definition for lattices. An element $I$ in a poset $X$ is a largest elementPosetlargest element in if $a \preceq I$ for all $a \in X$. $I$ largest element in a lattice An element 

mathlib `IsLeast` (defines):

> {α : Type u_1} → [LE α] → Set α → α → Prop

mathlib `OrderBot` (related):

> (statement unavailable in extraction data)

Justification: Dual.

verdict: ok
note: 

## 31. `boolean-theorem-partial-order` — proposed: **exact** (confidence 0.9)

kind: result | lean_verified: not_applicable

Textbook:

> Let $L$ be a nonempty set with two binary operations $\vee$ and $\wedge$ satisfying the commutative, associative, idempotent, and absorption laws. We can define a partial order on $L$ by $a \preceq b$ if $a \vee b = b$. Furthermore, $L$ is a lattice with respect to $\preceq$ if for all $a, b \in L$, we define the least upper bound and greatest lower bound of $a$ and $b$ by $a \vee b$ and $a \wedge b$, respectively.

mathlib `Lattice.mk'` (primary):

> {α : Type u_1} →   [inst : Max α] →     [inst_1 : Min α] →       (∀ (a b : α), a ⊔ b = b ⊔ a) →         (∀ (a b c : α), a ⊔ b ⊔ c = a ⊔ (b ⊔ c)) →           (∀ (a b : α), a ⊓ b = b ⊓ a) →             (∀ (a b c : α), a ⊓ b ⊓ c = a ⊓ (b ⊓ c)) →               (∀ (a b : α), a ⊔ a ⊓ b = a) → (∀ (a b : α), a ⊓ (a ⊔ b) = a) → Lattice α

Justification: Corrected in v2 (A3-004): Judson T3 (commutative idempotent operations with absorption yield a lattice via a <= b iff a v b = b) is exactly the constructor Lattice.mk' (Order/Lattice.lean:206).

verdict: ok
note: Correct after the Brief 9 fix.

## 32. `term-boolean-infimum` — proposed: **reformulated** (confidence 0.9)

kind: term | lean_verified: not_applicable

Textbook:

> Let $Y$ be a subset of a poset $X$. An element $u$ in $X$ is an upper boundUpper bound of $Y$ if $a \preceq u$ for every element $a \in Y$. If $u$ is an upper bound of $Y$ such that $u \preceq v$ for every other upper bound $v$ of $Y$, then $u$ is called a least upper boundLeast upper bound or supremumSupremum of $Y$. An element $l$ in $X$ is said to be a lower boundLower bound of $Y$ if $l \preceq a$ for all $a \in Y$. If $l$ is a lower bound of $Y$ such that $k \preceq l$ for every other lower bound $k$ of $Y$, then $l$ is called a greatest lower boundGreatest lower bound or infimumInfimum o

mathlib `IsGLB` (primary):

> {α : Type u_1} → [LE α] → Set α → α → Prop

Justification: Corrected in v2 (A3-005): dual of supremum; IsGLB is the faithful realization, sInf exists only in complete lattices.

verdict: unsure
note: Realization fixed (IsGLB), but the label should now be exact, not reformulated: IsGLB is the faithful counterpart.

## 33. `judson-boolean-theorem-1` — proposed: **exact** (confidence 0.95)

kind: result | lean_verified: not_applicable

Textbook:

> Let $Y$ be a nonempty subset of a poset $X$. If $Y$ has a least upper bound, then $Y$ has a unique least upper bound. If $Y$ has a greatest lower bound, then $Y$ has a unique greatest lower bound.

mathlib `IsLUB.unique` (defines):

> ∀ {α : Type u_1} [inst : PartialOrder α] {s : Set α} {a b : α}, IsLUB s a → IsLUB s b → a = b

Justification: Judson T1: the least upper bound of a subset, if it exists, is unique. IsLUB.unique : IsLUB s a -> IsLUB s b -> a = b is exactly this.

verdict: ok
note: 

## 34. `term-boolean-lower-bound` — proposed: **exact** (confidence 0.95)

kind: term | lean_verified: not_applicable

Textbook:

> Let $Y$ be a subset of a poset $X$. An element $u$ in $X$ is an upper boundUpper bound of $Y$ if $a \preceq u$ for every element $a \in Y$. If $u$ is an upper bound of $Y$ such that $u \preceq v$ for every other upper bound $v$ of $Y$, then $u$ is called a least upper boundLeast upper bound or supremumSupremum of $Y$. An element $l$ in $X$ is said to be a lower boundLower bound of $Y$ if $l \preceq a$ for all $a \in Y$. If $l$ is a lower bound of $Y$ such that $k \preceq l$ for every other lower bound $k$ of $Y$, then $l$ is called a greatest lower boundGreatest lower bound or infimumInfimum o

mathlib `lowerBounds` (defines):

> {α : Type u_1} → [LE α] → Set α → Set α

Justification: Dual of upper bound.

verdict: ok
note: 

## 35. `term-boolean-distributive` — proposed: **exact** (confidence 0.95)

kind: term | lean_verified: not_applicable

Textbook:

> In a lattice $L$, the binary operations $\vee$ and $\wedge$ satisfy commutative and associative laws; however, they need not satisfy the distributive law a \wedge ( b \vee c ) = (a \wedge b ) \vee ( a \wedge c ); however, in ${\mathcal P}(X)$ the distributive law is satisfied since A \cap ( B \cup C ) = (A \cap B ) \cup ( A \cap C ) for $A, B, C \in {\mathcal P}(X)$. We will say that a lattice $L$ is distributiveLatticedistributive if the following distributive law holds: a \wedge ( b \vee c ) = (a \wedge b ) \vee ( a \wedge c ) for all $a, b, c \in L$.

mathlib `DistribLattice` (defines):

> (statement unavailable in extraction data)

Justification: Distributive lattice — exact match.

verdict: ok
note: 

## 36. `judson-boolean-theorem-6` — proposed: **exact** (confidence 0.9)

kind: result | lean_verified: not_applicable

Textbook:

> Let $B$ be a Boolean algebra. Then $a \vee I = I$ and $a \wedge O = O$ for all $a \in B$. If $a \vee b = a \vee c$ and $a \wedge b = a \wedge c$ for $a, b, c \in B$, then $b = c$. If $a \vee b = I$ and $a \wedge b = O$, then $b = a'$. $(a')'=a$ for all $a \in B$. $I' = O$ and $O' = I$. $(a \vee b)' = a' \wedge b'$ and $(a \wedge b)' = a' \vee b'$ De Morgan's lawsfor Boolean algebras(De Morgan's Laws).

mathlib `compl_sup` (related):

> (statement unavailable in extraction data)

mathlib `compl_inf` (related):

> ∀ {α : Type u} {x y : α} [inst : BooleanAlgebra α], (x ⊓ y)ᶜ = xᶜ ⊔ yᶜ

Justification: Judson T6: De Morgan laws and involution — compl_sup/compl_inf (De Morgan), compl_compl (involution).

verdict: ok
note: 

## 37. `term-boolean-series-parallel-circuits` — proposed: **none** (confidence 0.95)

kind: term | lean_verified: not_applicable

Textbook:

> We can build more complicated electrical circuits out of series and parallel circuits by replacing any switch in the circuit with one of these two fundamental types of circuits. Circuits constructed in this manner are called Circuitseries-parallelseries-parallel circuits.

Justification: Circuit terminology.

verdict: ok
note: 

## 38. `term-boolean-supremum` — proposed: **reformulated** (confidence 0.9)

kind: term | lean_verified: not_applicable

Textbook:

> Let $Y$ be a subset of a poset $X$. An element $u$ in $X$ is an upper boundUpper bound of $Y$ if $a \preceq u$ for every element $a \in Y$. If $u$ is an upper bound of $Y$ such that $u \preceq v$ for every other upper bound $v$ of $Y$, then $u$ is called a least upper boundLeast upper bound or supremumSupremum of $Y$. An element $l$ in $X$ is said to be a lower boundLower bound of $Y$ if $l \preceq a$ for all $a \in Y$. If $l$ is a lower bound of $Y$ such that $k \preceq l$ for every other lower bound $k$ of $Y$, then $l$ is called a greatest lower boundGreatest lower bound or infimumInfimum o

mathlib `IsLUB` (primary):

> {α : Type u_1} → [LE α] → Set α → α → Prop

Justification: Corrected in v2 (A3-005): Judson supremum is the least upper bound itself, faithfully IsLUB; sSup exists only in complete lattices and was the wrong realization for a general-lattice concept.

verdict: unsure
note: Realization fixed (IsLUB), but the label should now be exact, not reformulated.

## 39. `term-boolean-lattice` — proposed: **exact** (confidence 0.9)

kind: term | lean_verified: not_applicable

Textbook:

> On many posets it is possible to define binary operations by using the greatest lower bound and the least upper bound of two elements. A latticeLatticedefinition of is a poset $L$ such that every pair of elements in $L$ has a least upper bound and a greatest lower bound. The least upper bound of $a, b \in L$ is called the joinJoin of $a$ and $b$ and is denoted by $a \vee b$. $a \vee b$ join of $a$ and $b$ The greatest lower bound of $a, b \in L$ is called the meetMeet of $a$ and $b$ and is denoted by $a \wedge b$. $a \wedge b$ meet of $a$ and $b$

mathlib `Lattice` (defines):

> (statement unavailable in extraction data)

Justification: Judson: poset in which every pair has a lub and a glb. mathlib Lattice is the same content packaged as a typeclass with binary sup/inf.

verdict: ok
note: 

## 40. `term-boolean-reflexive` — proposed: **reformulated** (confidence 0.6)

kind: term | lean_verified: not_applicable

Textbook:

> The relation is reflexive: $(a, a) \in P$ for all $a \in X$.

mathlib `IsRefl` (boundary):

> (statement unavailable in extraction data)

Justification: Reflexivity in mathlib lives as refl lemmas per relation and in the IsRefl typeclass family, which sits outside the extracted order scope; represented here by its boundary realization. Reworded in v2 final: positive form, no absence claim.

verdict: ok
note: 
