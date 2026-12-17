import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {K : Type u} [inst : CommRing K] [IsDomain K] {L : Type u_3} [inst_1 : Field L] [inst_2 : Algebra K L] {x : L},
  IsIntegral K x → (minpoly K x).natDegree ∣ Module.finrank K L := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {K : Type u} [inst : CommRing K] [IsDomain K] {L : Type u_3} [inst_1 : Field L] [inst_2 : Algebra K L] {x : L},
  IsIntegral K x → (minpoly K x).natDegree ∣ Module.finrank K L := by
  aesop
