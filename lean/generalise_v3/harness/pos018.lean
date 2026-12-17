import Mathlib

-- TIER1-EXACT
example : ∀ {R : Type u} [inst : CommRing R] [NoZeroDivisors R] {p q : Polynomial R},
  p ∣ q → q.natDegree ≤ p.natDegree → q.leadingCoeff ∣ p.leadingCoeff → Associated p q := by
  exact?

-- TIER1-AESOP
example : ∀ {R : Type u} [inst : CommRing R] [NoZeroDivisors R] {p q : Polynomial R},
  p ∣ q → q.natDegree ≤ p.natDegree → q.leadingCoeff ∣ p.leadingCoeff → Associated p q := by
  aesop

-- TIER2 PUnit
example : {p q : Polynomial PUnit},
  p ∣ q → q.natDegree ≤ p.natDegree → q.leadingCoeff ∣ p.leadingCoeff → Associated p q := by decide
