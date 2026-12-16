import Mathlib

set_option maxHeartbeats 800000 in
theorem instance_a : ∀ {F : Type u_1} {M : Type u_2} {N : Type u_3} [inst : Monoid M] [inst_1 : Monoid N] {f : F} {x : M}
  [inst_2 : FunLike F M N] [MonoidHomClass F M N] [IsLocalHom f], Irreducible (f x) → Irreducible x := by
  exact?

theorem instance_b : ∀ {F : Type u_1} {α : Type u_2} {β : Type u_3} [inst : Monoid α] [inst_1 : Monoid β] [inst_2 : FunLike F α β]
  [MonoidHomClass F α β] (f : F) [IsLocalHom f] (a : α), f a ∈ nonunits β ↔ a ∈ nonunits α := by
  exact?