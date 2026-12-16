import Mathlib

-- @@PrincipalIdealRing.to_uniqueFactorizationMonoid|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} [inst : CommRing R] [NoZeroDivisors R] [IsPrincipalIdealRing R], UniqueFactorizationMonoid R := by aesop?
