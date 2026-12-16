import Mathlib

theorem ringiso_trans {R S T : Type*} [Ring R] [Ring S] [Ring T]
    (e1 : R ≃+* S) (e2 : S ≃+* T) :
    ∃ (e3 : R ≃+* T), ∀ x, e3 x = e2 (e1 x) :=
  ⟨e1.trans e2, fun x => rfl⟩
