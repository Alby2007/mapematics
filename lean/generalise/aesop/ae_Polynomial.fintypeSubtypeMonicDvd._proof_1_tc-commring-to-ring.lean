import Mathlib

-- @@Polynomial.fintypeSubtypeMonicDvd._proof_1|tc-commring-to-ring
example : ∀ {D : Type*} [inst : Ring D] (f : Polynomial D),
  Fintype { g // g.Monic ∧ g ∣ f } = Fintype { g // g.Monic ∧ g ∣ f } := by aesop?
