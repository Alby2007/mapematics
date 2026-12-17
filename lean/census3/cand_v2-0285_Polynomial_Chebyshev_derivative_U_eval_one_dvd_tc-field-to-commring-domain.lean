import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {𝔽 : Type u_3} [inst : CommRing 𝔽] [IsDomain 𝔽] (n : ℤ), 3 ∣ (↑n + 2) * (↑n + 1) * ↑n := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {𝔽 : Type u_3} [inst : CommRing 𝔽] [IsDomain 𝔽] (n : ℤ), 3 ∣ (↑n + 2) * (↑n + 1) * ↑n := by
  aesop
