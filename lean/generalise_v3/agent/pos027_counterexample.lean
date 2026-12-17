import Mathlib

-- the universal is refuted at Type 0, which refutes the universe-polymorphic form.
-- pos 27 refutation: NoZeroDivisors (R/I) ↔ I.IsPrime is FALSE for two-sided ideals
-- of general rings: the top ideal's quotient is the trivial ring, which HAS
-- NoZeroDivisors (Subsingleton.to_noZeroDivisors), but ⊤ is not prime.
theorem pos027_counterexample :
    ¬ ∀ {R : Type} [Ring R] (I : Ideal R) [I.IsTwoSided], NoZeroDivisors (R ⧸ I) ↔ I.IsPrime := by
  intro h
  have h2 := h (R := ZMod 2) (⊤ : Ideal (ZMod 2))
  -- the quotient ZMod 2 ⧸ ⊤ is a subsingleton, so it has no zero divisors
  have hnz : NoZeroDivisors (ZMod 2 ⧸ (⊤ : Ideal (ZMod 2))) := by
    apply Subsingleton.to_noZeroDivisors
  -- but ⊤ is not prime, since prime ideals are proper
  have hnprime : ¬ (⊤ : Ideal (ZMod 2)).IsPrime := by
    intro hp
    exact hp.1 rfl
  exact hnprime (h2.1 hnz)
