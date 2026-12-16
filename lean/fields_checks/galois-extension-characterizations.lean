import Mathlib

-- Judson (galois extension characterizations): Let $E$ be a field extension of $F$. Then the following statements are equivalent. $E$ is a finite, normal, separable extension of $F$. $E$ is a splitting field over $F$ of a separable polynomial. $F = E_G$ for some finite group $G$ of automorphisms of $E$.

set_option maxHeartbeats 800000 in
theorem check_galois_extension_characterizations  {F E : Type*} [Field F] [Field E] [Algebra F E] :
    IsGalois F E ↔ Algebra.IsSeparable F E ∧ Normal F E := by
  exact?
