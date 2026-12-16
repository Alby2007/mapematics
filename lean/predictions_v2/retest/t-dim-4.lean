import Mathlib

theorem rank_nullity_free_finite {R : Type*} [CommRing R] (M N : Type*)
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    [Module.Free R M] [Module.Free R N] [Module.Finite R M] [Module.Finite R N]
    (phi : M →ₗ[R] N) (hphi : Function.Surjective phi) :
    Module.finrank R M = Module.finrank R N + Module.finrank R (LinearMap.ker phi) := by
  classical
  -- the surjection splits because N is projective
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective phi
    (LinearMap.range_eq_top_of_surjective phi hphi)
  -- hs : phi ∘ₗ s = LinearMap.id, so phi (s x) = x pointwise
  have hsφ : ∀ x, phi (s x) = x := fun x => by
    have h := LinearMap.congr_fun hs x
    simp [LinearMap.comp_apply] at h
    exact h
  -- range s and ker phi are complementary
  have hcompl : IsCompl (LinearMap.range s) (LinearMap.ker phi) := by
    constructor
    · rw [disjoint_iff_inf_le]
      rintro x ⟨hxr, hxk⟩
      obtain ⟨y, hy⟩ := hxr
      rw [LinearMap.mem_ker] at hxk
      rw [← hy] at hxk
      have : y = 0 := by
        have h1 := hsφ y
        rw [hxk] at h1
        exact h1.symm.trans (by simp) |> fun h => by
          simp at h ⊢
          exact h
      subst this
      simp at hy
      simp [← hy]
    · rw [codisjoint_iff_le_sup]
      intro x _
      rw [Submodule.mem_sup]
      refine ⟨s (phi x), ⟨phi x, rfl⟩, x - s (phi x), ?_, by abel⟩
      rw [LinearMap.mem_ker, map_sub, hsφ, sub_self]
  -- the equivalence M ≅ range s × ker phi
  have e : M ≃ₗ[R] (LinearMap.range s) × (LinearMap.ker phi) :=
    (Submodule.prodEquivOfIsCompl _ _ hcompl).symm
  -- range s ≅ N because s is injective (phi is a left inverse)
  have hsI : Function.Injective s := by
    intro a b h
    have h1 := hsφ a
    have h2 := hsφ b
    rw [← h1, ← h2, h]
  have es : (LinearMap.range s) ≃ₗ[R] N := (LinearEquiv.ofInjective s hsI).symm
  have hfinr : Module.Finite R (LinearMap.range s) :=
    Module.Finite.of_surjective s.rangeRestrict s.rangeRestrict_surjective
  have hfinprod : Module.Finite R ((LinearMap.range s) × (LinearMap.ker phi)) :=
    Module.Finite.equiv e
  have hfink : Module.Finite R (LinearMap.ker phi) := by
    exact Module.Finite.of_surjective (LinearMap.snd R _ _)
      (LinearMap.snd_surjective R _ _)
  have key1 : Module.finrank R M = Module.finrank R ((LinearMap.range s) × (LinearMap.ker phi)) :=
    LinearEquiv.finrank_eq e
  have key2 : Module.finrank R ((LinearMap.range s) × (LinearMap.ker phi))
      = Module.finrank R (LinearMap.range s) + Module.finrank R (LinearMap.ker phi) :=
    Module.finrank_prod
  have key3 : Module.finrank R (LinearMap.range s) = Module.finrank R N :=
    LinearEquiv.finrank_eq es
  rw [key1, key2, key3, add_comm]
