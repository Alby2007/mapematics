import Mathlib

theorem frobenius_ringhom_commring {R : Type*} [CommRing R] (p : ℕ) [Fact (Nat.Prime p)]
    [CharP R p] :
    ∃ (f : R →+* R), ∀ x, f x = x ^ p :=
  ⟨frobenius R p, fun x => frobenius_def p x⟩
