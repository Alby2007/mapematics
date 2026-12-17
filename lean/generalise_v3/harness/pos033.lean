import Mathlib

-- TIER1-EXACT
example : ∀ {R : Type u} {M : Type w} [inst : CommRing R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M] (f : M →ₗ[R] M)
  (v : M), (LinearIndependent R fun n => (f ^ n) v) ↔ ∀ (p : Polynomial R), ((Polynomial.aeval f) p) v = 0 → p = 0 := by
  exact?

-- TIER1-AESOP
example : ∀ {R : Type u} {M : Type w} [inst : CommRing R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M] (f : M →ₗ[R] M)
  (v : M), (LinearIndependent R fun n => (f ^ n) v) ↔ ∀ (p : Polynomial R), ((Polynomial.aeval f) p) v = 0 → p = 0 := by
  aesop

-- TIER2 ZMod 2
example : {M : Type w} [inst : CommRing ZMod 2] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module ZMod 2 M] (f : M →ₗ[ZMod 2] M)
  (v : M), (LinearIndependent ZMod 2 fun n => (f ^ n) v) ↔ ∀ (p : Polynomial ZMod 2), ((Polynomial.aeval f) p) v = 0 → p = 0 := by decide

-- TIER2 ZMod 3
example : {M : Type w} [inst : CommRing ZMod 3] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module ZMod 3 M] (f : M →ₗ[ZMod 3] M)
  (v : M), (LinearIndependent ZMod 3 fun n => (f ^ n) v) ↔ ∀ (p : Polynomial ZMod 3), ((Polynomial.aeval f) p) v = 0 → p = 0 := by decide

-- TIER2 ZMod 4
example : {M : Type w} [inst : CommRing ZMod 4] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module ZMod 4 M] (f : M →ₗ[ZMod 4] M)
  (v : M), (LinearIndependent ZMod 4 fun n => (f ^ n) v) ↔ ∀ (p : Polynomial ZMod 4), ((Polynomial.aeval f) p) v = 0 → p = 0 := by decide

-- TIER2 ZMod 6
example : {M : Type w} [inst : CommRing ZMod 6] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module ZMod 6 M] (f : M →ₗ[ZMod 6] M)
  (v : M), (LinearIndependent ZMod 6 fun n => (f ^ n) v) ↔ ∀ (p : Polynomial ZMod 6), ((Polynomial.aeval f) p) v = 0 → p = 0 := by decide

-- TIER2 ZMod 8
example : {M : Type w} [inst : CommRing ZMod 8] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module ZMod 8 M] (f : M →ₗ[ZMod 8] M)
  (v : M), (LinearIndependent ZMod 8 fun n => (f ^ n) v) ↔ ∀ (p : Polynomial ZMod 8), ((Polynomial.aeval f) p) v = 0 → p = 0 := by decide
