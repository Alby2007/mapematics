import Mathlib

-- @@Ideal.eq_map_of_comap_eq_ker_sup|tc-commring-to-ring
example : ∀ {A : Type*} {B : Type*} [inst : Ring A] [inst_1 : CommRing B] (f : A →+* B),
  Function.Surjective ⇑f → ∀ {I : Ideal B} {J : Ideal A}, Ideal.comap f I = RingHom.ker f ⊔ J → I = Ideal.map f J := by exact?
