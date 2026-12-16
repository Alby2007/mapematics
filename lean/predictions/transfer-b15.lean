import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_b15 : ∀ {A : Type u_1} [inst : Field A] {R : Type u_3} {S : Type u_4} {T : Type u_5} [inst_1 : CommRing R] [IsDomain R]
  [inst_3 : Ring S] [inst_4 : Ring T] [IsDomain S] [IsDomain T] [inst_7 : Algebra R S] [inst_8 : Algebra A T]
  [Algebra.IsIntegral R S] {f : R ≃+* A} {g : S ≃+* T},
  (algebraMap A T).comp ↑f = (↑g).comp (algebraMap R S) → ∀ (x : S), Polynomial.map (↑f) (Polynomial.content R x) = Polynomial.content A (g x) := by
  exact?
