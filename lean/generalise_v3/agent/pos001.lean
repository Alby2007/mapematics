import Mathlib

-- pos 1: not_linearIndependent_iff with AddCommMonoid instead of AddCommGroup
theorem pos001 {ι : Type u'} {R : Type u_2} {M : Type u_4} [Ring R] [AddCommMonoid M] [Module R M]
    {v : ι → M} [Fintype ι] :
    ¬LinearIndependent R v ↔ ∃ g, ∑ i, g i • v i = 0 ∧ ∃ i, g i ≠ 0 := by
  rw [linearIndependent_iff']
  simp only [not_forall]
  constructor
  · intro ⟨w, hw, hneq⟩
    exact ⟨w, hw, hneq⟩
  · intro ⟨w, hw, hneq⟩
    exact ⟨w, hw, hneq⟩
