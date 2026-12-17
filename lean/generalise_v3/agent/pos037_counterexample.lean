import Mathlib

theorem pos037_counterexample :
    ¬ ∀ {G : Type} [LeftCancelMonoid G] (x : G), IsOfFinOrder x := by
  intro h
  have hx := h (G := Multiplicative ℕ) (Multiplicative.ofAdd 1)
  have hinj : Function.Injective fun n : ℕ => (Multiplicative.ofAdd 1 : Multiplicative ℕ) ^ n := by
    intro a b hab
    have h2 := congrArg Multiplicative.toAdd hab
    rw [toAdd_pow, toAdd_pow] at h2
    simp at h2
    exact h2
  exact not_isOfFinOrder_of_injective_pow hinj hx
