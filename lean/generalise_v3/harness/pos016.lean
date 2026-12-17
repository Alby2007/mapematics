import Mathlib

-- TIER1-EXACT
example : ∀ {R : Type u} {M : Type w} [inst : CommRing R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M] (f : M →ₗ[R] M)
  {p q : Polynomial R}, IsCoprime p q → ((Polynomial.aeval f) p).range ⊔ ((Polynomial.aeval f) q).range = ⊤ := by
  exact?

-- TIER1-AESOP
example : ∀ {R : Type u} {M : Type w} [inst : CommRing R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M] (f : M →ₗ[R] M)
  {p q : Polynomial R}, IsCoprime p q → ((Polynomial.aeval f) p).range ⊔ ((Polynomial.aeval f) q).range = ⊤ := by
  aesop

-- TIER2 ZMod 2
example : {M : Type w} [inst : CommRing ZMod 2] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module ZMod 2 M] (f : M →ₗ[ZMod 2] M)
  {p q : Polynomial ZMod 2}, IsCoprime p q → ((Polynomial.aeval f) p).range ⊔ ((Polynomial.aeval f) q).range = ⊤ := by decide

-- TIER2 ZMod 3
example : {M : Type w} [inst : CommRing ZMod 3] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module ZMod 3 M] (f : M →ₗ[ZMod 3] M)
  {p q : Polynomial ZMod 3}, IsCoprime p q → ((Polynomial.aeval f) p).range ⊔ ((Polynomial.aeval f) q).range = ⊤ := by decide

-- TIER2 ZMod 4
example : {M : Type w} [inst : CommRing ZMod 4] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module ZMod 4 M] (f : M →ₗ[ZMod 4] M)
  {p q : Polynomial ZMod 4}, IsCoprime p q → ((Polynomial.aeval f) p).range ⊔ ((Polynomial.aeval f) q).range = ⊤ := by decide

-- TIER2 ZMod 6
example : {M : Type w} [inst : CommRing ZMod 6] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module ZMod 6 M] (f : M →ₗ[ZMod 6] M)
  {p q : Polynomial ZMod 6}, IsCoprime p q → ((Polynomial.aeval f) p).range ⊔ ((Polynomial.aeval f) q).range = ⊤ := by decide

-- TIER2 ZMod 8
example : {M : Type w} [inst : CommRing ZMod 8] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module ZMod 8 M] (f : M →ₗ[ZMod 8] M)
  {p q : Polynomial ZMod 8}, IsCoprime p q → ((Polynomial.aeval f) p).range ⊔ ((Polynomial.aeval f) q).range = ⊤ := by decide
