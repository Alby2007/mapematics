import Mathlib

-- fixture: the pos17-class statement — /ₘ over a plain CommRing (should FAIL to elaborate)
example : ∀ {K : Type u_1} [inst : CommRing K] (f : Polynomial K) {a : K},
  Polynomial.X - Polynomial.C a ∣ f /ₘ (Polynomial.X - Polynomial.C a) →
    Polynomial.X - Polynomial.C a ∣ Polynomial.derivative f := by sorry

-- control: a well-formed statement (should elaborate)
example : ∀ {K : Type u_1} [inst : CommRing K] (f : Polynomial K), f = f := by sorry
