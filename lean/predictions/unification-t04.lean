import Mathlib

set_option maxHeartbeats 800000 in
theorem instance_a : ∀ {S : Type u_1} [inst : Semigroup S] {a x y x' y' : S},
  SemiconjBy a x y → SemiconjBy a x' y' → SemiconjBy a (x * x') (y * y') := by
  exact?

theorem instance_b : ∀ {R : Type u} [inst : NonUnitalNonAssocRing R] {a x y x' y' : R},
  SemiconjBy a x y → SemiconjBy a x' y' → SemiconjBy a (x - x') (y - y') := by
  exact?