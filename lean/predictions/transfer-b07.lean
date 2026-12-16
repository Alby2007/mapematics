import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_b07 : ∀ {K : Type u_2} {S : Type u_4} [inst : CommRing S] [inst_1 : Field K] [inst_2 : Algebra K S] [inst_3 : IsDomain S]
  {x y : S}, IsIntegral K x → (IsConjRoot K x y ↔ y ∈ (IsCoprime K x).rootSet S) := by
  exact?
