import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_b13 : ∀ {F : Type u} {E : Type v} [inst : Field F] [inst_1 : Field E] [inst_2 : Algebra F E] (q : ℕ) [hF : ExpChar F q]
  [inst_3 : ExpChar E q] {a : E},
  IsSeparable F a → Polynomial.content F ((frobenius E q) a) = Polynomial.map (frobenius F q) (Polynomial.content F a) := by
  exact?
