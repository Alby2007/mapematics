import Mathlib

open Ideal

-- REFUTATION 1: the weakened candidate
--   {R : Type*} → [Ring R] → (I : Ideal R) → CommRing (R ⧸ I)
-- is false. Counterexample: R = Matrix (Fin 2) (Fin 2) (ZMod 2), I = ⊥.
-- A CommRing instance on R ⧸ ⊥ cannot exist: equality in R ⧸ ⊥ is equality
-- in R, so commutativity of the quotient would force commutativity of R.

theorem matrix_witness_neq :
    (fun i j => if i = 0 ∧ j = 0 then (1 : ZMod 2) else 0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) *
    (fun i j => if i = 0 ∧ j = 1 then (1 : ZMod 2) else 0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠
    (fun i j => if i = 0 ∧ j = 1 then (1 : ZMod 2) else 0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) *
    (fun i j => if i = 0 ∧ j = 0 then (1 : ZMod 2) else 0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  decide

theorem refutation_quotient_commring
    (inst : CommRing (Matrix (Fin 2) (Fin 2) (ZMod 2) ⧸ (⊥ : Ideal (Matrix (Fin 2) (Fin 2) (ZMod 2))))) :
    False := by
  let e : Matrix (Fin 2) (Fin 2) (ZMod 2) := fun i j => if i = 0 ∧ j = 0 then (1 : ZMod 2) else 0
  let f : Matrix (Fin 2) (Fin 2) (ZMod 2) := fun i j => if i = 0 ∧ j = 1 then (1 : ZMod 2) else 0
  haveI := inst
  have hq : (Ideal.Quotient.mk ⊥ (e * f)) = Ideal.Quotient.mk ⊥ (f * e) := by
    have h1 : Ideal.Quotient.mk (⊥ : Ideal (Matrix (Fin 2) (Fin 2) (ZMod 2))) e *
              Ideal.Quotient.mk (⊥ : Ideal (Matrix (Fin 2) (Fin 2) (ZMod 2))) f =
              Ideal.Quotient.mk (⊥ : Ideal (Matrix (Fin 2) (Fin 2) (ZMod 2))) f *
              Ideal.Quotient.mk (⊥ : Ideal (Matrix (Fin 2) (Fin 2) (ZMod 2))) e := mul_comm _ _
    simpa only [← map_mul] using h1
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
    have h1 : (QuotientGroup.mk s : Equiv.Perm (Fin 3) ⧸ (⊥ : Subgroup _)) *
              (QuotientGroup.mk t : Equiv.Perm (Fin 3) ⧸ (⊥ : Subgroup _)) =
              (QuotientGroup.mk t : Equiv.Perm (Fin 3) ⧸ (⊥ : Subgroup _)) *
              (QuotientGroup.mk s : Equiv.Perm (Fin 3) ⧸ (⊥ : Subgroup _)) := mul_comm _ _
    simpa only [← map_mul] using h1
  -- equality in the quotient by ⊥ means equality in G
  have key : (s * t) * (t * s)⁻¹ ∈ (⊥ : Subgroup (Equiv.Perm (Fin 3))) :=
    QuotientGroup.eq.mp hq
  rw [Subgroup.mem_bot] at key
  have hfinal : s * t = t * s := eq_of_mul_inv_eq_one key
  exact perm_swap_neq hfinal
