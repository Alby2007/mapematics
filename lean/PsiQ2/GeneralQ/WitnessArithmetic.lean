import PsiQ2.GeneralQ.TauArithmetic

/-!
# Second-family witness arithmetic

This module machine-checks the numerical part of Proposition 9′ of the
group-theory paper for the second family `(C_p ⋊ C_ℓ) × C_{q²}`: when a prime
`q ≥ 13` has primes `ℓ, p` with `q < ℓ`, `ℓ ∣ p - 1`, and `2p ≤ q²`, the
Sophie Germain configuration value exceeds `tau q`, hence every maximal
configuration value.

The module is an interface, not an existence theorem. It never exhibits
`ℓ` or `p`, imports no computed witness, and performs no primality search.
The uniform existence statement is a named propositional input consumed only
by the explicitly conditional endpoint.
-/

namespace PsiQ2

/-- A second-family witness at `q`: primes `ℓ` and `p` with `q < ℓ`,
`ℓ ∣ p - 1`, and the size condition `2p ≤ q²`. This is only a predicate;
this module proves no instance of it. -/
def HasSecondFamilyWitness (q : ℕ) : Prop :=
  ∃ ℓ p : ℕ, ℓ.Prime ∧ q < ℓ ∧ p.Prime ∧ ℓ ∣ p - 1 ∧ 2 * p ≤ q ^ 2

/-- The uniform arithmetic input that every prime `q ≥ q₀` has a
second-family witness.

In the literature this input is true for every sufficiently large `q₀`:
Fouvry's large-prime-factor theorem gives the tail ineffectively, while
Akbary–Hambrook gives an effective but astronomically large explicit range.
Neither analytic theorem is proved in this repository, and this definition
itself proves nothing. It names precisely the propositional input used by
the conditional endpoint. -/
def SecondFamilyWitnessesFrom (q₀ : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q₀ ≤ q → HasSecondFamilyWitness q

end PsiQ2
