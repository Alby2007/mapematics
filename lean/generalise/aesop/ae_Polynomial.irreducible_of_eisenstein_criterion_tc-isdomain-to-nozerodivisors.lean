import Mathlib

-- @@Polynomial.irreducible_of_eisenstein_criterion|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} [inst : CommRing R] [NoZeroDivisors R] {f : Polynomial R} {P : Ideal R},
  P.IsPrime →
    f.leadingCoeff ∉ P →
      (∀ (n : ℕ), ↑n < f.degree → f.coeff n ∈ P) → 0 < f.degree → f.coeff 0 ∉ P ^ 2 → f.IsPrimitive → Irreducible f := by aesop?
