import Mathlib

-- calibration: a trivially true statement exact? should close
example : ∀ (n : ℕ), n + 0 = n := by
  exact?

-- calibration: a true group statement in weakened form
example : ∀ {G : Type*} [inst : Monoid G] (a : G), a * 1 = a := by
  exact?
