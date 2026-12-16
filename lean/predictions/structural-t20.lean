import Mathlib

set_option maxHeartbeats 800000 in
theorem check_structural_t20 : ∀ {k : Type u} [inst : Field k] [Field k] (x : k), IsSquare x := by
  aesop
