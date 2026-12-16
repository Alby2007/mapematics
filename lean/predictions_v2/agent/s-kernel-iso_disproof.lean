import Mathlib

open Pi

-- Counterexample to s-kernel-iso (backward direction): the statement claims that
-- for a surjective ring hom f, the mere EXISTENCE of some ring iso R ~=+* S forces
-- ker f = bot. Take R = S = (Nat -> ZMod 2) with pointwise ring structure and f the
-- shift hom. Then R ~=+* R trivially (so an iso exists), f is surjective, but the
-- kernel contains the nonzero function supported at 0.

/-- The shift ring endomorphism of Nat-indexed sequences. -/
def shiftHom : (ℕ → ZMod 2) →+* (ℕ → ZMod 2) where
  toFun g := fun n => g (n + 1)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem shiftHom_surjective : Function.Surjective shiftHom := by
  intro h
  refine ⟨fun n => Nat.rec 0 (fun m _ => h m) n, ?_⟩
  funext n
  exact rfl

theorem shiftHom_ker_nontrivial : RingHom.ker shiftHom ≠ ⊥ := by
  intro hk
  -- the function delta0 = if n = 0 then 1 else 0 is in the kernel but nonzero
  have hmem : (fun n => if n = 0 then 1 else 0) ∈ RingHom.ker shiftHom := by
    rw [RingHom.mem_ker]
    funext n
    show (if n + 1 = 0 then (1 : ZMod 2) else 0) = 0
    simp
  rw [hk] at hmem
  -- membership in bot means the function is zero
  have hz : (fun n => if n = 0 then 1 else 0) = (0 : ℕ → ZMod 2) := by
    rwa [Ideal.mem_bot] at hmem
  have h0 := congrFun hz 0
  simp at h0

theorem kernel_iso_backward_false :
    ∃ (f : (ℕ → ZMod 2) →+* (ℕ → ZMod 2)) (_ : Function.Surjective f),
      Nonempty ((ℕ → ZMod 2) ≃+* (ℕ → ZMod 2)) ∧ RingHom.ker f ≠ ⊥ :=
  ⟨shiftHom, shiftHom_surjective, ⟨RingEquiv.refl _⟩, shiftHom_ker_nontrivial⟩
