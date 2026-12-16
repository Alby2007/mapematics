import Mathlib

theorem unification_linearindependent_forgetful {R M N : Type*} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    {ι : Type*} {v : ι → M →ₗ[R] N} (hv : LinearIndependent R v) :
    LinearIndependent R (fun i => (v i : M → N)) := by
  -- the coercion into the pi-module of plain functions is linear and injective
  let coeLM : (M →ₗ[R] N) →ₗ[R] (M → N) :=
    { toFun := fun f => f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker coeLM = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro f g h
    exact LinearMap.ext fun x => congrFun h x
  have := hv.map' coeLM hker
  exact this
