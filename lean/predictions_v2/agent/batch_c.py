W = {
't-fiso-3': '''import Mathlib

theorem ring_iso_of_ker_bot_surjective {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hk : RingHom.ker f = ⊥) (hs : Function.Surjective f) :
    ∃ (e : R ≃+* S), ∀ x, e x = f x := by
  have hinj : Function.Injective f := by
    rw [← RingHom.injective_iff_ker_eq_bot]
    exact hk
  exact ⟨RingEquiv.ofBijective f ⟨hinj, hs⟩, fun x => rfl⟩
''',
't-fin-3': '''import Mathlib

theorem finite_domain_card_primepow {R : Type*} [CommRing R] [IsDomain R] [Finite R] [Nontrivial R] :
    ∃ (p n : ℕ), Nat.Prime p ∧ n > 0 ∧ Nat.card R = p ^ n := by
  letI := Fintype.ofFinite R
  letI := isField_of_isDomain_of_isFinite R
  exact FiniteField.card' R
''',
't-frac-4': '''import Mathlib

theorem localization_is_fraction {R : Type*} [CommRing R] (M : Submonoid R)
    (z : Localization M) :
    ∃ (x : R) (m : M), z * algebraMap R (Localization M) m = algebraMap R (Localization M) x := by
  obtain ⟨⟨x, m⟩, hx⟩ := IsLocalization.surj M z
  exact ⟨x, m, hx⟩
''',
't-frac-3': '''import Mathlib

theorem localization_universal {R : Type*} [CommRing R] (M : Submonoid R)
    {T : Type*} [CommRing T] (f : R →+* T) (hf : ∀ m ∈ M, IsUnit (f m)) :
    ∃ (g : Localization M →+* T), ∀ x, g (algebraMap R (Localization M) x) = f x := by
  refine ⟨IsLocalization.lift (M := M) (S := Localization M) hf, fun x => ?_⟩
  exact IsLocalization.lift_eq (M := M) (S := Localization M) hf x
''',
't-dim-3': '''import Mathlib

theorem basis_cardinality_invariant_ring {R : Type*} [CommRing R] [Nontrivial R]
    {M : Type*} [AddCommGroup M] [Module R M] {ι ι' : Type*}
    (b : Module.Basis ι R M) (b' : Module.Basis ι' R M) :
    Nonempty (ι ≃ ι') :=
  ⟨Module.Basis.indexEquiv b b'⟩
''',
's-constructible-ring': '''import Mathlib

theorem structural_fraction_representation {R : Type*} [CommRing R] [IsDomain R]
    (x : FractionRing R) :
    ∃ (a : R) (b : R), b ≠ 0 ∧ x * algebraMap R (FractionRing R) b = algebraMap R (FractionRing R) a := by
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors R) x
  exact ⟨a, b, hb, hx⟩
''',
't-dim-5': '''import Mathlib

theorem rank_span_singleton_ring {R : Type*} [CommRing R] [IsDomain R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M]
    (x : M) (hx : x ≠ 0) :
    Module.finrank R (Submodule.span R {x}) = 1 := by
  haveI : Module.NoTorsion R M x := by
    infer_instance
  sorry
''',
's-kernel-iso': '''import Mathlib

theorem structural_kernel_iso {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hs : Function.Surjective f) :
    (RingHom.ker f = ⊥) ↔ Nonempty (R ≃+* S) := by
  constructor
  · intro hk
    have hinj : Function.Injective f := by
      rw [← RingHom.injective_iff_ker_eq_bot]; exact hk
    exact ⟨RingEquiv.ofBijective f ⟨hinj, hs⟩⟩
  · intro ⟨e⟩
    -- if an iso exists, f need not be injective — this direction is FALSE in general
    sorry
''',
}
import os
for rid, body in W.items():
    with open(f'lean/predictions_v2/agent/{rid}.lean', 'w', encoding='utf-8', newline='\n') as fh:
        fh.write(body)
print('batch c written:', len(W))
