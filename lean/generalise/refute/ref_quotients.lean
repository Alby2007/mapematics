import Mathlib

open Ideal

-- REFUTATION 1: the weakened candidate
--   {R : Type*} → [Ring R] → (I : Ideal R) → CommRing (R ⧸ I)
-- is false. Counterexample: R = Matrix (Fin 2) (Fin 2) (ZMod 2), I = ⊥.
-- equality in R ⧸ ⊥ is equality in R, so a commutative quotient would
-- force R commutative — contradicted by explicit matrices.

theorem matrix_witness_neq :
    !![1, 0; 0, 0] * !![0, 1; 0, 0] ≠ !![0, 1; 0, 0] * !![1, 0; 0, 0] := by decide

theorem refutation_quotient_commring
    (inst : CommRing (Matrix (Fin 2) (Fin 2) (ZMod 2) ⧸ (⊥ : Ideal (Matrix (Fin 2) (Fin 2) (ZMod 2))))) :
    False := by
  haveI := inst
  let e : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 0, 0]
  let f : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 0, 0]
  have hq : (Ideal.Quotient.mk (⊥ : Ideal (Matrix (Fin 2) (Fin 2) (ZMod 2)))) (e * f) =
            (Ideal.Quotient.mk (⊥ : Ideal (Matrix (Fin 2) (Fin 2) (ZMod 2)))) (f * e) := by
    calc (Ideal.Quotient.mk (⊥ : Ideal (Matrix (Fin 2) (Fin 2) (ZMod 2)))) (e * f)
        = (Ideal.Quotient.mk (⊥ : Ideal (Matrix (Fin 2) (Fin 2) (ZMod 2)))) e *
          (Ideal.Quotient.mk (⊥ : Ideal (Matrix (Fin 2) (Fin 2) (ZMod 2)))) f := map_mul _ _ _
      _ = (Ideal.Quotient.mk (⊥ : Ideal (Matrix (Fin 2) (Fin 2) (ZMod 2)))) f *
          (Ideal.Quotient.mk (⊥ : Ideal (Matrix (Fin 2) (Fin 2) (ZMod 2)))) e := mul_comm _ _
      _ = (Ideal.Quotient.mk (⊥ : Ideal (Matrix (Fin 2) (Fin 2) (ZMod 2)))) (f * e) := (map_mul _ _ _).symm
  rw [Ideal.Quotient.eq] at hq
  rw [Ideal.mem_bot] at hq
  have hfinal : e * f = f * e := sub_eq_zero.mp hq
  exact matrix_witness_neq hfinal

-- REFUTATION 2: the weakened candidate
--   {G : Type*} → [Group G] → (N : Subgroup G) → CommGroup (G ⧸ N)
-- is false. Counterexample: G = Equiv.Perm (Fin 3), N = ⊥.

theorem perm_swap_neq :
    (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) * Equiv.swap 1 2 ≠
    Equiv.swap 1 2 * Equiv.swap 0 1 := by decide

theorem refutation_quotient_commgroup
    (inst : CommGroup (Equiv.Perm (Fin 3) ⧸ (⊥ : Subgroup (Equiv.Perm (Fin 3))))) :
    False := by
  haveI := inst
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let t : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hq : (QuotientGroup.mk (s * t) : Equiv.Perm (Fin 3) ⧸ (⊥ : Subgroup _)) =
            QuotientGroup.mk (t * s) := by
    calc (QuotientGroup.mk (s * t) : Equiv.Perm (Fin 3) ⧸ (⊥ : Subgroup _))
        = (QuotientGroup.mk s : Equiv.Perm (Fin 3) ⧸ (⊥ : Subgroup _)) *
          (QuotientGroup.mk t : Equiv.Perm (Fin 3) ⧸ (⊥ : Subgroup _)) := map_mul _ _ _
      _ = (QuotientGroup.mk t : Equiv.Perm (Fin 3) ⧸ (⊥ : Subgroup _)) *
          (QuotientGroup.mk s : Equiv.Perm (Fin 3) ⧸ (⊥ : Subgroup _)) := mul_comm _ _
      _ = QuotientGroup.mk (t * s) := (map_mul _ _ _).symm
  have key : (s * t) * (t * s)⁻¹ ∈ (⊥ : Subgroup (Equiv.Perm (Fin 3))) :=
    QuotientGroup.eq.mp hq
  rw [Subgroup.mem_bot] at key
  have hfinal : s * t = t * s := eq_of_mul_inv_eq_one key
  exact perm_swap_neq hfinal
