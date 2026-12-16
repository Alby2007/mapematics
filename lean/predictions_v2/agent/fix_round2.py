W = {
# mem_map_iff has implicit I, y — don't apply to y explicitly
't-norm-3': '''import Mathlib

theorem ideal_map_of_surjective {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (I : Ideal R) :
    ∃ (J : Ideal S), ∀ y, y ∈ J ↔ ∃ x ∈ I, f x = y :=
  ⟨Ideal.map f I, fun y => Ideal.mem_map_iff_of_surjective f hf⟩
''',
# frobenius: frobenius R p needs ExpChar (synthesizes); frobenius_def p x : (frobenius R p) x = x^p
't-fin-4': '''import Mathlib

theorem frobenius_ringhom_commring {R : Type*} [CommRing R] (p : ℕ) [Fact (Nat.Prime p)]
    [CharP R p] :
    ∃ (f : R →+* R), ∀ x, f x = x ^ p :=
  ⟨frobenius R p, fun x => frobenius_def p x⟩
''',
# restructured unit inverse proof
't-iso-4': '''import Mathlib

theorem ringiso_map_one_inv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    e 1 = 1 ∧ ∀ (x : R) (hx : IsUnit x), ∃ y, x * y = 1 ∧ e x * e y = 1 := by
  refine ⟨map_one e, fun x hx => ?_⟩
  obtain ⟨u, hu⟩ := hx
  subst hu
  refine ⟨(u⁻¹ : Rˣ), Units.mul_inv u, ?_⟩
  rw [← map_mul, Units.mul_inv, map_one]
''',
# natDegree = 0 means p = C a; a nonzero in a division ring is a unit
't-fld-4': '''import Mathlib

theorem poly_degree_zero_isunit {D : Type*} [DivisionRing D]
    {p : Polynomial D} (h : p.natDegree = 0) (hp : p ≠ 0) :
    IsUnit p := by
  rw [Polynomial.natDegree_eq_zero] at h
  obtain ⟨a, ha⟩ := h
  subst ha
  have ha0 : a ≠ 0 := by
    intro hc; apply hp; rw [hc, Polynomial.C_0]
  exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha0)
''',
}
import os
for rid, body in W.items():
    with open(f'lean/predictions_v2/agent/{rid}.lean', 'w', encoding='utf-8', newline='\n') as fh:
        fh.write(body)
print('round-2 fixes written:', len(W))
