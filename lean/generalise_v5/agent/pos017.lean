import Mathlib

-- pos17: finite domains are fields — Fintype.fieldOfDomain constructs the instance directly

theorem pos17_proof : ∀ (K : Type u_1) [inst : CommRing K] [IsDomain K] [inst_1 : Fintype K] (p : ℕ) [CharP K p],
    ∃ n, Nat.Prime p ∧ Fintype.card K = p ^ ↑n := by
  intro K _ _ _ p hcp
  haveI := hcp
  letI := Classical.decEq K
  letI : Field K := Fintype.fieldOfDomain K
  obtain ⟨n, hp, hcard⟩ := FiniteField.card K p
  exact ⟨n.val, hp, hcard⟩
