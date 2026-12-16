/-
SUPERSEDED: this pre-retest version contains a `sorry` and must not be cited.
Use lean/predictions_v2/retest/t-dim-2.lean instead (sorry-free, three-case analysis).
Marked in Brief 10 Part A2 per the independent review.
-/
import Mathlib

theorem tower_law_rings {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Module.Free R S] [Module.Free S T] [Module.Finite R S] [Module.Finite S T] :
    Module.finrank R T = Module.finrank S T * Module.finrank R S := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · -- over a subsingleton ring every module is a subsingleton; all finranks vanish
    haveI := hR
    have hT : Module.finrank R T = 0 := by
      rw [Module.finrank_eq_zero_iff]
      exact fun x => ⟨0, Subsingleton.elim _ _⟩
    sorry
  · -- nontrivial case: rank conditions synthesize and the library tower law applies
    exact (Module.finrank_mul_finrank R S T).symm
