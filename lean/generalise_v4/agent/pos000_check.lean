import Mathlib
open Polynomial

-- strategy: library search — is the weakened statement already provable?
example : ∀ {a : ℤ} {p q : Polynomial ℤ}, a ≠ 0 → (p ∣ Polynomial.C a * q ↔ p ∣ q) := by
  intro a p q ha
  exact?
