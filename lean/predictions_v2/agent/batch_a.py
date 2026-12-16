import os
os.makedirs('lean/predictions_v2/agent', exist_ok=True)
W = {
't-fiso-1': '''import Mathlib

theorem first_isomorphism_ring {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) :
    Nonempty ((R ⧸ RingHom.ker f) ≃+* S) :=
  ⟨RingHom.quotientKerEquivOfSurjective f hf⟩
''',
't-iso-1': '''import Mathlib

theorem ringiso_symm {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    ∃ (e2 : S ≃+* R), ∀ x y, e2 (e x) = x ∧ e (e2 y) = y :=
  ⟨e.symm, fun x y => ⟨e.symm_apply_apply x, e.apply_symm_apply y⟩⟩
''',
't-iso-2': '''import Mathlib

theorem ringiso_trans {R S T : Type*} [Ring R] [Ring S] [Ring T]
    (e1 : R ≃+* S) (e2 : S ≃+* T) :
    ∃ (e3 : R ≃+* T), ∀ x, e3 x = e2 (e1 x) :=
  ⟨e1.trans e2, fun x => rfl⟩
''',
't-iso-3': '''import Mathlib

theorem ringiso_of_bijective {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Bijective f) :
    ∃ (e : R ≃+* S), ∀ x, e x = f x :=
  ⟨RingEquiv.ofBijective f hf, fun x => rfl⟩
''',
't-norm-1': '''import Mathlib

theorem ring_kernel_is_ideal {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    ∃ (I : Ideal R), ∀ x, x ∈ I ↔ f x = 0 :=
  ⟨RingHom.ker f, fun x => RingHom.mem_ker⟩
''',
't-hom-8': '''import Mathlib

theorem ringhom_range_subring {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    ∃ (s : Subring S), ∀ y, y ∈ s ↔ ∃ x, f x = y :=
  ⟨f.range, fun y => RingHom.mem_range⟩
''',
't-norm-4': '''import Mathlib

theorem ideal_comap_is_ideal {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (J : Ideal S) :
    ∃ (I : Ideal R), ∀ x, x ∈ I ↔ f x ∈ J :=
  ⟨Ideal.comap f J, fun x => Iff.rfl⟩
''',
't-fiso-2': '''import Mathlib

theorem quotient_ker_embeds {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    ∃ (i : (R ⧸ RingHom.ker f) →+* S), Function.Injective i :=
  ⟨RingHom.kerLift f, RingHom.kerLift_injective f⟩
''',
't-dim-1': '''import Mathlib

theorem module_finrank_self_ring {R : Type*} [Ring R] :
    Module.finrank R R = 1 :=
  Module.finrank_self R
''',
't-lin-2': '''import Mathlib

theorem linearcomp_is_linear_ring {R : Type*} [CommRing R] {M N P : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    ∃ (h : M →ₗ[R] P), ∀ x, h x = g (f x) :=
  ⟨g.comp f, fun x => rfl⟩
''',
}
for rid, body in W.items():
    with open(f'lean/predictions_v2/agent/{rid}.lean', 'w', encoding='utf-8', newline='\n') as fh:
        fh.write(body)
print('batch a written:', len(W))
