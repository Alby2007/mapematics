import Mathlib

theorem frobenius_injective_finite {R : Type*} [CommRing R] [Finite R] (p : ℕ)
    [Fact (Nat.Prime p)] [CharP R p] :
    Function.Injective (fun x : R => x ^ p) := by exact?
