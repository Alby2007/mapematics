import Mathlib
open Ideal
-- hail-mary probe: does the reverse direction follow at weakened generality via any instance recovery?
theorem pos8_reverse_probe {R : Type u} [CommSemiring R] [IsPrincipalIdealRing R] [NoZeroDivisors R] [Nontrivial R] {p : R}
    (hp : p ≠ 0) (hmax : Ideal.IsMaximal (R ∙ p)) : Irreducible p := by
  exact?
