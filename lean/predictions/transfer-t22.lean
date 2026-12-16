import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_t22 : ∀ {R : Type u_2} {S : Type u_1} [inst : CommRing R] [inst_1 : CommRing S] [inst_2 : Algebra R S] {x : S} [IsDomain S]
  {y : S}, y ≠ x → (Polynomial.aeval y) (Polynomial.X R x) = 0 → Polynomial.eval y (minpolyDiv R x) = 0 := by
  exact?
