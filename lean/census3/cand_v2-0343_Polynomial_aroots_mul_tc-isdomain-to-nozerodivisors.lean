import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [NoZeroDivisors T] [inst_2 : CommRing S] [inst_3 : IsDomain S]
  [inst_4 : Algebra T S] [Module.IsTorsionFree T S] {p q : Polynomial T},
  p * q ≠ 0 → (p * q).aroots S = p.aroots S + q.aroots S := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [NoZeroDivisors T] [inst_2 : CommRing S] [inst_3 : IsDomain S]
  [inst_4 : Algebra T S] [Module.IsTorsionFree T S] {p q : Polynomial T},
  p * q ≠ 0 → (p * q).aroots S = p.aroots S + q.aroots S := by
  aesop
