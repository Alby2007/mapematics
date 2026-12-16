import Mathlib

theorem ringiso_map_one_inv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    e 1 = 1 ∧ ∀ (x : R) (hx : IsUnit x), ∃ y, x * y = 1 ∧ e x * e y = 1 := by
  refine ⟨map_one e, fun x hx => ?_⟩
  obtain ⟨u, hu⟩ := hx
  subst hu
  refine ⟨(u⁻¹ : Rˣ), Units.mul_inv u, ?_⟩
  rw [← map_mul, Units.mul_inv, map_one]
