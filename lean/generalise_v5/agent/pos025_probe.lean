import Mathlib
-- final probe: any automation close the semiring version directly?
theorem probe25 {α : Type u} [CommSemiring α] [NoZeroDivisors α] [Nontrivial α] {x y : α}
    (h1 : x ∣ y) (h2 : y ∣ x) : Associated x y := by
  exact?
