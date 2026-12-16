import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_t28 : ∀ {R : Type u_1} {A : Type u_2} [inst : CommSemiring R] [inst_1 : CommRing A] [inst_2 : Algebra R A] (s : Multiset A)
  {x : A},
  x ∈ s →
    ∀ {p : Polynomial R},
      (Polynomial.mapAlg R A) p = (Multiset.map (fun x => minpoly - Polynomial.C x) s).prod →
        (Polynomial.aeval x) p = 0 := by
  exact?
