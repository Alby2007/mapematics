import Mathlib

-- @@orderOf_dvd_natCard|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] (x : G), orderOf x ∣ Nat.card G := by aesop?
