import Mathlib
open Ideal

-- pos8: trivial ring closed by hp : p != 0; nontrivial recovers IsDomain directly
theorem pos8_proof : ∀ {R : Type u} [inst : CommSemiring R] [IsPrincipalIdealRing R] [NoZeroDivisors R] {p : R},
    p ≠ 0 → (Irreducible p ↔ Ideal.IsMaximal (R ∙ p)) := by
  intro R _ hpir hnzd p hp
  rcases subsingleton_or_nontrivial R with hs | hn
  · exfalso
    exact hp (Subsingleton.elim p 0)
  · haveI : IsDomain R := ⟨⟩
    exact Ideal.irreducible_iff_isMaximal_span_singleton hp
