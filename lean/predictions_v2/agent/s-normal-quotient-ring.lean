import Mathlib

theorem structural_quotient_additive {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] :
    ∃ (H : AddSubgroup R), ∀ x : R, x ∈ H ↔ x ∈ I := by
  refine ⟨{ carrier := I, zero_mem' := I.zero_mem, add_mem' := fun ha hb => I.add_mem ha hb,
            neg_mem' := fun ha => I.neg_mem ha }, fun x => Iff.rfl⟩
