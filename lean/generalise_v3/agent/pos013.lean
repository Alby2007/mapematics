import Mathlib

theorem pos013 {R : Type u_4} [Ring R] (I : Ideal R) [I.IsTwoSided] (hqf : IsField (R ⧸ I)) :
    I.IsMaximal := by
  apply Ideal.isMaximal_iff.2
  constructor
  · intro h
    rcases hqf.exists_pair_ne with ⟨⟨x⟩, ⟨y⟩, hxy⟩
    exact hxy (Ideal.Quotient.eq.2 (mul_one (x - y) ▸ I.mul_mem_left _ h))
  · intro J x hIJ hxnI hxJ
    rcases hqf.mul_inv_cancel (mt Ideal.Quotient.eq_zero_iff_mem.1 hxnI) with ⟨⟨y⟩, hy⟩
    have hyx : Ideal.Quotient.mk I (y * x) = 1 := by
      rw [map_mul, hqf.mul_comm, ← map_mul]
      exact hy
    rw [← zero_add (1 : R), ← sub_self (y * x), sub_add]
    exact J.sub_mem (J.mul_mem_left _ hxJ) (hIJ (Ideal.Quotient.eq.1 hyx))
