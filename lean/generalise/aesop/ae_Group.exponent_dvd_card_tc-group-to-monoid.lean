import Mathlib

-- @@Group.exponent_dvd_card|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] [inst_1 : Fintype G], Monoid.exponent G ∣ Fintype.card G := by aesop?
