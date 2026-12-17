import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {R : Type u_2} [inst : CommRing R] {ι : Type u_3} {I : ι → Ideal R}, Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → R), ∃ r, ∀ (i : ι), r - x i ∈ I i := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {R : Type u_2} [inst : CommRing R] {ι : Type u_3} {I : ι → Ideal R}, Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → R), ∃ r, ∀ (i : ι), r - x i ∈ I i := by
  aesop
