import Mathlib

theorem structural_galois_order_degree {F E : Type*} [Field F] [Field E]
    [Algebra F E] [IsGalois F E] [FiniteDimensional F E] :
    Nat.card (E ≃ₐ[F] E) = Module.finrank F E := by exact?
