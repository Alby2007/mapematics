import Mathlib

-- Judson (fundamental theorem of galois theory): Let $F$ be a finite field or a field of characteristic zero. If $E$ is a finite normal extension of $F$ with Galois group $G(E/F)$, then the following statements are true. The map $K \mapsto G(E/K)$ is a bijection of subfields $K$ of $E$ containing $F$ with the subgroups of $G(E/F)$. If $F \subset K \subset E$, then [E:K] = |G(E/K)| \text{ and } [K:F] = [G(E/F):G(E/K)]. $F \subset K \subset L \subset E$ if and only if $\{ \identity \} \subset G(E/L) \subset G(E/K) \subset G(E/F)$. $K$ is a normal extension of $F$ if and only if $G(E/K)$ is a normal subgroup of $G( E/F)$. In this case G(K/F) \c

set_option maxHeartbeats 800000 in
theorem check_fundamental_theorem_of_galois_theory_p1  {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (K : IntermediateField F E) :
    IntermediateField.fixedField K.fixingSubgroup = K := by
  exact?
