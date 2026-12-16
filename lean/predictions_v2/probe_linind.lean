import Mathlib

#check @LinearIndependent.map'
#check @LinearMap.coe_toAddMonoidHom
#check @LinearIndependent.of_comp
#check @Function.Injective.linearIndependent
#check @Pi.module
example {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] :
    ∃ (f : (M →ₗ[R] N) →ₗ[R] (M → N)), Function.Injective f := by
  exact?
