import Mathlib

set_option maxHeartbeats 800000 in
theorem instance_a : ∀ {G : Type u_1} [inst : AddGroup G] {k : Set G}
  {p : (x y : G) → x ∈ AddSubgroup.closure k → y ∈ AddSubgroup.closure k → Prop},
  (∀ (x y : G) (hx : x ∈ k) (hy : y ∈ k), p x y ⋯ ⋯) →
    (∀ (x : G) (hx : x ∈ AddSubgroup.closure k), p 0 x ⋯ hx) →
      (∀ (x : G) (hx : x ∈ AddSubgroup.closure k), p x 0 hx ⋯) →
        (∀ (x y z : G) (hx : x ∈ AddSubgroup.closure k) (hy : y ∈ AddSubgroup.closure k)
            (hz : z ∈ AddSubgroup.closure k), p x z hx hz → p y z hy hz → p (x + y) z ⋯ hz) →
          (∀ (y z x : G) (hy : y ∈ AddSubgroup.closure k) (hz : z ∈ AddSubgroup.closure k)
              (hx : x ∈ AddSubgroup.closure k), p x y hx hy → p x z hx hz → p x (y + z) hx ⋯) →
            (∀ (x y : G) (hx : x ∈ AddSubgroup.closure k) (hy : y ∈ AddSubgroup.closure k),
                p x y hx hy → p (-x) y ⋯ hy) →
              (∀ (x y : G) (hx : x ∈ AddSubgroup.closure k) (hy : y ∈ AddSubgroup.closure k),
                  p x y hx hy → p x (-y) hx ⋯) →
                ∀ {x y : G} (hx : x ∈ AddSubgroup.closure k) (hy : y ∈ AddSubgroup.closure k), p x y hx hy := by
  exact?

theorem instance_b : ∀ {R : Type u} [inst : NonAssocSemiring R] {s : Set R}
  {p : (x y : R) → x ∈ Subsemiring.closure s → y ∈ Subsemiring.closure s → Prop},
  (∀ (x y : R) (hx : x ∈ s) (hy : y ∈ s), p x y ⋯ ⋯) →
    (∀ (x : R) (hx : x ∈ Subsemiring.closure s), p 0 x ⋯ hx) →
      (∀ (x : R) (hx : x ∈ Subsemiring.closure s), p x 0 hx ⋯) →
        (∀ (x : R) (hx : x ∈ Subsemiring.closure s), p 1 x ⋯ hx) →
          (∀ (x : R) (hx : x ∈ Subsemiring.closure s), p x 1 hx ⋯) →
            (∀ (x y z : R) (hx : x ∈ Subsemiring.closure s) (hy : y ∈ Subsemiring.closure s)
                (hz : z ∈ Subsemiring.closure s), p x z hx hz → p y z hy hz → p (x + y) z ⋯ hz) →
              (∀ (x y z : R) (hx : x ∈ Subsemiring.closure s) (hy : y ∈ Subsemiring.closure s)
                  (hz : z ∈ Subsemiring.closure s), p x y hx hy → p x z hx hz → p x (y + z) hx ⋯) →
                (∀ (x y z : R) (hx : x ∈ Subsemiring.closure s) (hy : y ∈ Subsemiring.closure s)
                    (hz : z ∈ Subsemiring.closure s), p x z hx hz → p y z hy hz → p (x * y) z ⋯ hz) →
                  (∀ (x y z : R) (hx : x ∈ Subsemiring.closure s) (hy : y ∈ Subsemiring.closure s)
                      (hz : z ∈ Subsemiring.closure s), p x y hx hy → p x z hx hz → p x (y * z) hx ⋯) →
                    ∀ {x y : R} (hx : x ∈ Subsemiring.closure s) (hy : y ∈ Subsemiring.closure s), p x y hx hy := by
  exact?