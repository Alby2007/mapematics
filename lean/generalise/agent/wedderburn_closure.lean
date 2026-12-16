import Mathlib

-- Attempt 2: explicit instance passing to control the diamond.
theorem wedderburn_card (K : Type*) [instdr : DivisionRing K] [Fintype K] (p : ℕ) [CharP K p] :
    ∃ n, Nat.Prime p ∧ Fintype.card K = p ^ n := by
  obtain ⟨n, hp, hq⟩ := @FiniteField.card K (littleWedderburn K) inferInstance p inferInstance
  exact ⟨n, hp, hq⟩
