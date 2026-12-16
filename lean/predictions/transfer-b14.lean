import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_b14 : ∀ {F : Type u} {E : Type v} [inst : Field F] [inst_1 : Field E] [inst_2 : Algebra F E] (q : ℕ) [hF : ExpChar F q]
  [inst_3 : ExpChar E q] (n : ℕ) {a : E},
  IsSeparable F a → Polynomial.content F ((iterateFrobenius E q n) a) = Polynomial.map (iterateFrobenius F q n) (Polynomial.content F a) := by
  exact?
