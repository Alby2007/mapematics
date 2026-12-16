import Mathlib

-- Boundary probe: finitefield-finitering pair.
-- Source theorem shape (true in finite fields): ∀ x, x^(card) = x  (Fermat/Frobenius form)
-- Transfer question: does it hold in small finite commutative rings?
-- Frozen search space: ZMod 2,4,6,8 with q = card.

-- ZMod 4, q = 4: x^4 = x for all x? — x = 2: 2^4 = 16 = 0 ≠ 2
example : (2 : ZMod 4)^4 ≠ (2 : ZMod 4) := by decide

-- the universal statement fails in ZMod 4
example : ¬ (∀ x : ZMod 4, x^4 = x) := by
  intro h
  have := h 2
  have hne : (2 : ZMod 4)^4 ≠ 2 := by decide
  exact hne this

-- ZMod 6 (squarefree): decide shows x^6 = x FAILS here too — the naive exponent
-- is wrong: for x^k = x to hold in ZMod n (squarefree) one needs k ≡ 1 mod (p-1)
-- for every prime p | n; for n = 6 that means k odd and k ≡ 1 mod 2 — k = 6 fails.
-- the correct exponent for 6 is 3 (= lambda(6)+1 since lambda(6) = lcm(1,2) = 2):
example : ∀ x : ZMod 6, x^3 = x := by decide

example : ¬ (∀ x : ZMod 6, x^6 = x) := by
  intro h
  have hne : (2 : ZMod 6)^6 ≠ 2 := by decide
  exact hne (h 2)

-- and ZMod 8?
example : ¬ (∀ x : ZMod 8, x^8 = x) := by
  intro h
  have := h 2
  have hne : (2 : ZMod 8)^8 ≠ 2 := by decide
  exact hne this
