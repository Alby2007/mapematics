import Mathlib

-- REFUTATION: SubgroupClass.toCommGroup._proof_1|tc-commgroup-to-group
-- "every subgroup of every group is commutative" — false: Perm(Fin 3) as its own
-- subgroup is noncommutative.

theorem refutation_subgroup_comm :
    ¬ (∀ {S : Type} (H : S) {G : Type} [Group G] [SetLike S G] [SubgroupClass S G] (a b : ↥H),
        a * b = b * a) := by
  intro h
  have key := h (⊤ : Subgroup (Equiv.Perm (Fin 3)))
                ⟨Equiv.swap 0 1, Subgroup.mem_top _⟩
                ⟨Equiv.swap 1 2, Subgroup.mem_top _⟩
  have hcoerce : ((⟨Equiv.swap 0 1, Subgroup.mem_top _⟩ * ⟨Equiv.swap 1 2, Subgroup.mem_top _⟩ : ↥(⊤ : Subgroup (Equiv.Perm (Fin 3)))) : Equiv.Perm (Fin 3))
               = ((⟨Equiv.swap 1 2, Subgroup.mem_top _⟩ * ⟨Equiv.swap 0 1, Subgroup.mem_top _⟩ : ↥(⊤ : Subgroup (Equiv.Perm (Fin 3)))) : Equiv.Perm (Fin 3)) := congrArg Subtype.val key
  rw [Subgroup.coe_mul, Subgroup.coe_mul] at hcoerce
  have hne : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) * Equiv.swap 1 2 ≠
             Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
  exact hne hcoerce
