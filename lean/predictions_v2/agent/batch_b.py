W = {
't-norm-3': '''import Mathlib

theorem ideal_map_of_surjective {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (I : Ideal R) :
    ∃ (J : Ideal S), ∀ y, y ∈ J ↔ ∃ x ∈ I, f x = y :=
  ⟨Ideal.map f I, fun y => Ideal.mem_map_iff_of_surjective f hf y⟩
''',
't-dim-2': '''import Mathlib

theorem tower_law_rings {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Module.Free R S] [Module.Free S T] [Module.Finite R S] [Module.Finite S T] :
    Module.finrank R T = Module.finrank S T * Module.finrank R S :=
  Module.finrank_mul_finrank R S T
''',
't-norm-6': '''import Mathlib

theorem ideal_exists_maximal {R : Type*} [Ring R] [Nontrivial R] :
    ∃ (M : Ideal R), M ≠ ⊤ ∧ ∀ I : Ideal R, M ≤ I → I = M ∨ I = ⊤ := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  refine ⟨M, hM.ne_top, fun I hle => ?_⟩
  rcases eq_or_lt_of_le hle with h | h
  · exact Or.inl h.symm
  · exact Or.inr (hM.1.2 I h)
''',
't-fin-4': '''import Mathlib

theorem frobenius_ringhom_commring {R : Type*} [CommRing R] (p : ℕ) [Fact (Nat.Prime p)]
    [CharP R p] :
    ∃ (f : R →+* R), ∀ x, f x = x ^ p :=
  ⟨frobenius R p, frobenius_def R p⟩
''',
't-iso-4': '''import Mathlib

theorem ringiso_map_one_inv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    e 1 = 1 ∧ ∀ (x : R) (hx : IsUnit x), ∃ y, x * y = 1 ∧ e x * e y = 1 := by
  refine ⟨map_one e, fun x hx => ?_⟩
  obtain ⟨u, hu⟩ := hx
  refine ⟨u.inv, ?_, ?_⟩
  · rw [← hu]; exact Units.mul_inv u
  · rw [← hu, ← map_mul, Units.mul_inv, map_one]
''',
't-fld-4': '''import Mathlib

theorem poly_degree_zero_isunit {D : Type*} [DivisionRing D]
    {p : Polynomial D} (h : p.natDegree = 0) (hp : p ≠ 0) :
    IsUnit p := by
  rw [Polynomial.isUnit_iff]
  refine ⟨p.coeff 0, ?_, ?_⟩
  · exact isUnit_iff_ne_zero.mpr (by
      intro hc
      apply hp
      rwa [Polynomial.natDegree_eq_zero] at h
      obtain ⟨a, ha⟩ := h
      rw [ha, hc, Polynomial.map_zero])
  · rw [Polynomial.natDegree_eq_zero] at h
    obtain ⟨a, ha⟩ := h
    exact ha
''',
't-vsm-1': '''import Mathlib

theorem ring_module_self_basis {R : Type*} [Ring R] :
    ∃ (b : Module.Basis (Fin 1) R R), True :=
  ⟨Module.Basis.singleton (Fin 1) R, trivial⟩
''',
's-ideal-intersection': '''import Mathlib

theorem structural_ideal_sInter {R : Type*} [Ring R] (s : Set (Ideal R)) (hs : s.Nonempty) :
    ∃ (K : Ideal R), ∀ x, x ∈ K ↔ ∀ I ∈ s, x ∈ I :=
  ⟨sInf s, fun x => Ideal.mem_sInf⟩
''',
's-normal-quotient-ring': '''import Mathlib

theorem structural_quotient_additive {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] :
    ∃ (H : AddSubgroup R), ∀ x : R, x ∈ H ↔ x ∈ I :=
  ⟨I.toAddSubmonoid.toAddSubgroup' , fun x => Iff.rfl⟩
''',
's-minpoly-char': '''import Mathlib

theorem structural_minpoly_char {R : Type*} [CommRing R] (p : ℕ) [Fact (Nat.Prime p)]
    [CharP R p] [Algebra (ZMod p) R] (x : R) (hx : IsAlgebraic (ZMod p) x) :
    ∃ (f : Polynomial (ZMod p)), f.Monic ∧ Polynomial.aeval x f = 0 :=
  ⟨minpoly (ZMod p) x, minpoly.monic hx, minpoly.aeval (ZMod p) x⟩
''',
}
import os
for rid, body in W.items():
    with open(f'lean/predictions_v2/agent/{rid}.lean', 'w', encoding='utf-8', newline='\n') as fh:
        fh.write(body)
print('batch b written:', len(W))
