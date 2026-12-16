W = {
's-normal-quotient-ring': '''import Mathlib

theorem structural_quotient_additive {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] :
    ∃ (H : AddSubgroup R), ∀ x : R, x ∈ H ↔ x ∈ I := by
  refine ⟨{ carrier := I, zero_mem' := I.zero_mem, add_mem' := fun ha hb => I.add_mem ha hb,
            neg_mem' := fun ha => I.neg_mem ha }, fun x => Iff.rfl⟩
''',
's-minpoly-char': '''import Mathlib

theorem structural_minpoly_char {R : Type*} [CommRing R] (p : ℕ) [Fact (Nat.Prime p)]
    [CharP R p] [Algebra (ZMod p) R] (x : R) (hx : IsAlgebraic (ZMod p) x) :
    ∃ (f : Polynomial (ZMod p)), f.Monic ∧ Polynomial.aeval x f = 0 :=
  ⟨minpoly (ZMod p) x, minpoly.monic hx.isIntegral, minpoly.aeval (ZMod p) x⟩
''',
't-fiso-3': '''import Mathlib

theorem ring_iso_of_ker_bot_surjective {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hk : RingHom.ker f = ⊥) (hs : Function.Surjective f) :
    ∃ (e : R ≃+* S), ∀ x, e x = f x := by
  have hinj : Function.Injective f := (RingHom.injective_iff_ker_eq_bot f).mpr hk
  exact ⟨RingEquiv.ofBijective f ⟨hinj, hs⟩, fun x => rfl⟩
''',
't-fin-3': '''import Mathlib

theorem finite_domain_card_primepow {R : Type*} [CommRing R] [IsDomain R] [Finite R] [Nontrivial R] :
    ∃ (p n : ℕ), Nat.Prime p ∧ n > 0 ∧ Nat.card R = p ^ n := by
  haveI := (Finite.isField_of_domain R).toField
  exact FiniteField.card' R
''',
't-frac-3': '''import Mathlib

theorem localization_universal {R : Type*} [CommRing R] (M : Submonoid R)
    {T : Type*} [CommRing T] (f : R →+* T) (hf : ∀ m ∈ M, IsUnit (f m)) :
    ∃ (g : Localization M →+* T), ∀ x, g (algebraMap R (Localization M) x) = f x := by
  refine ⟨IsLocalization.lift (S := Localization M) (g := f) (fun y => hf y y.2), fun x => ?_⟩
  exact IsLocalization.lift_eq (hg := fun y => hf y y.2) x
''',
}
import os
for rid, body in W.items():
    with open(f'lean/predictions_v2/agent/{rid}.lean', 'w', encoding='utf-8', newline='\n') as fh:
        fh.write(body)
print('round-3 fixes written')
