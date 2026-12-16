import Mathlib

-- @@orderOf_dvd_natCard|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] (x : G), orderOf x ∣ Nat.card G := by exact?
