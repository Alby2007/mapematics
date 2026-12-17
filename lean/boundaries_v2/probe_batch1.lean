import Mathlib

-- Pair: units-ringunit. In ZMod 6 not every nonzero element is a unit.
theorem zmod6_two_ne_zero : (2 : ZMod 6) ≠ 0 := by decide
theorem zmod6_two_not_unit : ¬ IsUnit (2 : ZMod 6) := by decide

-- Pair: finitefield-finitering. ZMod 6 is a finite commutative ring that is not
-- a field: zero divisors exist (2*3 = 0, both nonzero).
theorem zmod6_zero_divisor : (2 : ZMod 6) * 3 = 0 ∧ (2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 := by decide

-- Pair: group-ring. The multiplicative monoid of ZMod 4 is not a group:
-- 2 has no inverse.
theorem zmod4_two_no_inverse : ∀ x : ZMod 4, (2 : ZMod 4) * x ≠ 1 := by decide

-- Pair: dimension-rank. The Klein four group (ZMod 2 x ZMod 2, additive) is a
-- 2-dimensional ZMod 2-vector space but every element has order <= 2: the linear
-- dimension does not bound group-theoretic element order.
theorem klein_exponent_two : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by decide

-- Pair: quotientgroup-quotientring. Arithmetic in quotient structures:
-- in ZMod 12, 3*4 = 0 — nilpotent-free fails; but 3^2 = 9 ≠ 0 shows 3 is not
-- nilpotent either: quotient rings preserve less structure than quotient groups.
theorem zmod12_three_four : (3 : ZMod 12) * 4 = 0 := by decide
theorem zmod12_three_sq_ne_zero : (3 : ZMod 12)^2 ≠ 0 := by decide

-- Pair: homomorphism-ringhomomorphism. Kernel size controls injectivity in both,
-- but the kernel of a ring hom is an ideal not just a subgroup: in the
-- reduction ZMod 4 -> ZMod 2 the kernel {0,2} is closed under multiplication
-- by arbitrary ring elements, the ideal-absorption property. Machine-checked:
-- every element of form 2*x in ZMod 4 maps into the kernel set {0, 2}.
theorem zmod4_ideal_absorption : ∀ x : ZMod 4, (2 : ZMod 4) * x = 0 ∨ (2 : ZMod 4) * x = 2 := by decide
